import MedicalHarness.Studies.SH06A
import MedicalHarness.Studies.SH06B
import MedicalHarness.Studies.SH06C
import MedicalHarness.Studies.SH07B
import MedicalHarness.Studies.SH08C
import MedicalHarness.Unified.Core

/-! 顺序图中的点是同一病程内已经区分的处置机会。标签取已有动作的投影。
    none 表示未作所问动作。未记时，证据关系可容许多个标签。 -/
namespace MedicalHarness.Unified.ActionSequence

open MedicalHarness.Studies

namespace Order

variable {n : Nat} {A : Type} {E : Fin n → Fin n → Prop}

abbrev Path := @Relation.TransGen (Fin n)

/-- 时标只比较先后，允许在未定先后处补出顺序。 -/
def Clock (E : Fin n → Fin n → Prop) (t : Fin n → Nat) :=
  Function.Injective t ∧ ∀ i j, E i j → t i < t j

theorem follow {t} (h : Clock E t) {i j} (p : Path E i j) : t i < t j := by
  induction p with
  | single e => exact h.2 _ _ e
  | tail _ e ih => exact Nat.lt_trans ih (h.2 _ _ e)

theorem index_lt {i j : Fin n} {x y : Nat} (h : x < y) :
    x * n + i.val < y * n + j.val := by
  have b := Nat.mul_le_mul_right n h
  rw [Nat.succ_mul] at b
  omega

/-- 祖先数严格增加。同数时按点号打破并列，不宣称此顺序为原文所定。 -/
theorem clock_iff (E : Fin n → Fin n → Prop) :
    (∃ t, Clock E t) ↔ ∀ i, ¬Path E i i := by
  classical
  constructor
  · rintro ⟨_,h⟩ i p
    exact Nat.lt_irrefl _ (follow h p)
  · intro ac
    let prev := fun i => (List.finRange n).filter (fun k => decide (Path E k i))
    have mem (k i) : k ∈ prev i ↔ Path E k i := by simp [prev]
    have grow (i j) (e : E i j) : (prev i).length < (prev j).length := by
      have s : (prev i).Sublist (prev j) := by
        have eq : (prev j).filter (fun k => decide (Path E k i)) = prev i := by
          unfold prev
          rw [List.filter_filter]
          congr 1
          funext k
          by_cases a : Path E k i
          · simp [a, Relation.TransGen.tail a e]
          · simp [a]
        rw [← eq]
        exact List.filter_sublist
      apply Nat.lt_of_le_of_ne s.length_le
      intro eq
      have h : i ∈ prev j := (mem _ _).mpr (.single e)
      rw [← s.eq_of_length eq] at h
      exact ac i ((mem _ _).mp h)
    refine ⟨fun i => (prev i).length * n + i.val, ?_, fun i j e => index_lt (grow i j e)⟩
    intro i j h
    by_cases u : (prev i).length < (prev j).length
    · exact False.elim ((Nat.ne_of_lt (index_lt (i := i) (j := j) u)) h)
    by_cases v : (prev j).length < (prev i).length
    · exact False.elim ((Nat.ne_of_lt (index_lt (i := j) (j := i) v)) h.symm)
    have eq : (prev i).length = (prev j).length := by omega
    dsimp only at h
    rw [eq] at h
    exact Fin.ext (Nat.add_left_cancel h)

/-- 将指定点移到仅次于所有严格祖先的位置，其余点按原有次序平移。 -/
theorem earliest {t} (h : Clock E t) (i : Fin n) :
    ∃ u, Clock E u ∧ ∀ k, u k < u i ↔ Path E k i := by
  classical
  let early := fun k => k = i ∨ Path E k i
  let u := fun k => if early k then t k else t i + 1 + t k
  have bound (k) : early k → t k ≤ t i := by
    rintro (rfl|p)
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (follow h p)
  have keep (k j) (e : E k j) : early j → early k := by
    rintro (rfl|p)
    · exact .inr (.single e)
    · exact .inr (Relation.TransGen.trans (.single e) p)
  have ok : Clock E u := by
    constructor
    · intro k j eq
      apply h.1
      have a := bound k
      have b := bound j
      unfold u at eq
      split at eq <;> split at eq
      · exact eq
      · rename_i l _
        have := a l
        omega
      · rename_i _ r
        have := b r
        omega
      · exact Nat.add_left_cancel eq
    · intro k j e
      have a := bound k
      have b := keep k j e
      have c := h.2 k j e
      unfold u
      split <;> split
      · exact c
      · rename_i l _
        have := a l
        omega
      · rename_i l r
        exact False.elim (l (b r))
      · exact Nat.add_lt_add_left c _
  refine ⟨u, ok, fun k => ⟨?_,follow ok⟩⟩
  intro before
  by_cases a : early k
  · exact a.resolve_left (fun eq => Nat.ne_of_lt before (congrArg u eq))
  · have b : early i := .inl rfl
    simp [u,a,b] at before
    omega

theorem reversible {t} (h : Clock E t) {i j} (ne : i ≠ j) :
    (∃ u, Clock E u ∧ u i < u j) ↔ ¬Path E j i := by
  constructor
  · rintro ⟨_,ok,lt⟩ p
    exact Nat.lt_asymm lt (follow ok p)
  · intro no
    obtain ⟨u,ok,p⟩ := earliest h i
    exact ⟨u,ok,Nat.lt_of_le_of_ne (Nat.le_of_not_lt (no ∘ (p j).mp)) (fun e => ne (ok.1 e))⟩

def Fits (L : Fin n → Option A → Prop) (f : Fin n → Option A) := ∀ i, L i (f i)

def First (E : Fin n → Fin n → Prop) (L : Fin n → Option A → Prop) (a : A) :=
  ∃ t f i, Clock E t ∧ Fits L f ∧ f i = some a ∧ ∀ j, t j < t i → f j = none

/-- 未记的一点仍可先行，恰须有此选项，且它的每个严格祖先均可不作所问动作。
    这里每个点的标签可以独立补全。 -/
theorem first_iff {L : Fin n → Option A → Prop} {t} (h : Clock E t)
    (available : ∀ i, ∃ b, L i b) (a : A) :
    First E L a ↔ ∃ i, L i (some a) ∧ ∀ j, Path E j i → L j none := by
  constructor
  · rintro ⟨_,f,i,ok,fit,e,hid⟩
    exact ⟨i,e ▸ fit i,fun j p => (hid j (follow ok p)) ▸ fit j⟩
  · rintro ⟨i,act,hid⟩
    obtain ⟨u,ok,e⟩ := earliest h i
    let choice := fun j b => L j b ∧ (j = i → b = some a) ∧ (u j < u i → b = none)
    have live (j) : ∃ b, choice j b := by
      by_cases s : j = i
      · subst j
        exact ⟨_,act,fun _ => rfl,fun z => (Nat.lt_irrefl _ z).elim⟩
      by_cases z : u j < u i
      · exact ⟨_,hid j ((e j).mp z),fun k => (s k).elim,fun _ => rfl⟩
      obtain ⟨b,hb⟩ := available j
      exact ⟨b,hb,fun k => (s k).elim,fun k => (z k).elim⟩
    obtain ⟨f,r⟩ := (Core.fixed choice).mpr live
    exact ⟨u,f,i,ok,fun j => (r j).1,(r i).2.1 rfl,fun j => (r j).2.2⟩

theorem idle_iff {L : Fin n → Option A → Prop} {t} (h : Clock E t) :
    (∃ u f, Clock E u ∧ Fits L f ∧ ∀ i, f i = none) ↔ ∀ i, L i none :=
  ⟨fun ⟨_,_,_,ok,eq⟩ i => eq i ▸ ok i, fun all => ⟨t,fun _ => none,h,all,fun _ => rfl⟩⟩

end Order

namespace FirstAct

/-- 只问汗下。true 为汗，false 为下。三项各表示在至少一个允许补全中可见。 -/
structure Summary where
  idle : Bool
  sweat : Bool
  purge : Bool
  deriving DecidableEq

def allow (s : Summary) : Option Bool → Bool
  | none => s.idle
  | some true => s.sweat
  | some false => s.purge

def single : Option Bool → Summary
  | none => ⟨true,false,false⟩
  | some true => ⟨false,true,false⟩
  | some false => ⟨false,false,true⟩

def unknown : Summary := ⟨true,true,true⟩

def live (s : Summary) : Bool := s.idle || s.sweat || s.purge

def join (s t : Summary) : Summary :=
  ⟨s.idle && t.idle, s.sweat || (s.idle && t.sweat), s.purge || (s.idle && t.purge)⟩

def pick (a b : Option Bool) := a.orElse fun _ => b

/-- 两段各有补全且任意配对均可实现时，拼接只看前段有没有首项。 -/
theorem join_exact (s t : Summary) (b : Option Bool) (ht : live t) :
    allow (join s t) b ↔ ∃ x y, allow s x ∧ allow t y ∧ pick x y = b := by
  have ex : ∃ y, allow t y := by
    simp only [live,Bool.or_eq_true] at ht
    rcases ht with ((p|p)|p)
    · exact ⟨none,p⟩
    · exact ⟨some true,p⟩
    · exact ⟨some false,p⟩
  constructor
  · intro h
    suffices (b ≠ none ∧ allow s b) ∨ (s.idle ∧ allow t b) by
      rcases this with (⟨ne,a⟩|⟨a,v⟩)
      · obtain ⟨y,w⟩ := ex
        exact ⟨b,y,a,w,by cases b <;> simp_all [pick]⟩
      · exact ⟨none,b,a,v,rfl⟩
    rcases b with (_|(_|_)) <;> simpa [join,allow] using h
  · rintro ⟨(_|(_|_)), y,u,v,rfl⟩
    · rcases y with (_|(_|_)) <;> simp_all [pick,allow,join,Option.orElse]
    · simp_all [pick,allow,join,Option.orElse]
    · simp_all [pick,allow,join,Option.orElse]

theorem join_assoc (r s t : Summary) : join (join r s) t = join r (join s t) := by
  simp [join,Bool.and_assoc,Bool.and_or_distrib_left,Bool.or_assoc]

theorem empty (s : Summary) : join (single none) s = s ∧ join s (single none) = s := by
  simp [join,single]

def sequence : List Summary → Summary
  | [] => single none
  | s :: rest => join s (sequence rest)

theorem split (u v : List Summary) : sequence (u ++ v) = join (sequence u) (sequence v) := by
  induction u with
  | nil => exact (empty _).1.symm
  | cons s rest ih => simp only [List.cons_append,sequence,ih,join_assoc]

/-- 两段可在任何前后文中对调，当且仅当各方向新增的首项都已能在另一方向出现。 -/
theorem exchange (s t : Summary) :
    (∀ l r, join (join l (join s t)) r = join (join l (join t s)) r) ↔
      ((s.idle || !t.sweat || s.sweat) ∧ (t.idle || !s.sweat || t.sweat) ∧
       (s.idle || !t.purge || s.purge) ∧ (t.idle || !s.purge || t.purge)) := by
  have iff : (∀ l r, join (join l (join s t)) r = join (join l (join t s)) r) ↔
      join s t = join t s := by
    constructor
    · intro h
      simpa only [(empty _).1,(empty _).2] using h (single none) (single none)
    · intro h l r
      rw [h]
  rw [iff]
  clear iff
  cases s
  cases t
  decide +revert

/-- 第 90 条原批四支。先核对前件和结论，再将其解释为原定、实作两个首项的异或。 -/
def original (plan actual : Bool) :=
  let i : Nat := if plan then (if actual then 19 else 17) else (if actual then 18 else 20)
  let r := SH06C.readings[i]?
  r.map fun b => (b.line,b.groups,b.claim)

theorem old_table (plan actual : Bool) :
    original plan actual = some (469,
      [[if plan then "本当先汗" else "本当先下"],
       [if actual then (if plan then "先汗" else "反汗") else (if plan then "反下" else "先下")]],
      if plan ^^ actual then "逆" else "不为逆") := by
  cases plan <;> cases actual <;> decide

/-- 输出为可能判逆、可能判不逆，未确定有行动时不补判。 -/
def verdict (plan : Bool) (s : Summary) : Bool × Bool :=
  (allow s (some (!plan)), allow s (some plan))

theorem reversed (plan : Bool) :
    verdict plan (sequence [single (some true),single (some false)]) ≠
    verdict plan (sequence [single (some false),single (some true)]) := by
  cases plan <;> decide

theorem missing_is_open (plan : Bool) :
    verdict plan (sequence [unknown,single (some plan)]) = (true,true) ∧
    verdict plan (sequence [single none,single (some plan)]) = (false,true) ∧
    verdict plan (single none) = (false,false) := by
  cases plan <;> decide

def compatible (s t : Summary) :=
  s.sweat = t.sweat ∧ s.purge = t.purge ∧ (s.idle = t.idle ∨ (s.sweat ∧ s.purge))

theorem continued (s t : Summary) :
    (∀ p r, verdict p (join s r) = verdict p (join t r)) ↔ compatible s t := by
  constructor
  · intro h
    have a := h true (single none)
    have b := h true (single (some true))
    have c := h true (single (some false))
    simp [single,verdict,join,allow] at a b c
    unfold compatible
    grind
  · intro h p r
    obtain ⟨a,b,c⟩ := h
    cases p <;> rcases c with (e|⟨x,y⟩) <;> simp_all [verdict,allow,join]

theorem replacement (s t : Summary) :
    (∀ p l r, verdict p (join (join l s) r) = verdict p (join (join l t) r)) ↔
      compatible s t := by
  constructor
  · intro h
    apply (continued s t).mp
    intro p r
    simpa only [(empty _).1] using h p (single none) r
  · intro h p l r
    rw [join_assoc, join_assoc]
    have eq := (continued s t).mpr h true r
    simp only [verdict,allow,Bool.not_true,Prod.mk.injEq,join] at eq
    cases p <;> simp [verdict,allow,join,eq.1,eq.2]

/-- 只查逆与不逆时有一对不同状态始终不可分。加问有无实施即可分开。 -/
theorem richer :
    (∀ p l r, verdict p (join (join l unknown) r) =
      verdict p (join (join l ⟨false,true,true⟩) r)) ∧
    allow unknown none ≠ allow ⟨false,true,true⟩ none :=
  ⟨(replacement _ _).mpr ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩,by decide⟩

end FirstAct

namespace Occurrence

/-- 不同段落可以指定各自的一对实施事件。h 表示至少有一处须汗先，
    p 表示至少有一处须下先。同一事件可供多处引用。 -/
def Supports (h p : Prop) (n : Nat) :=
  ∃ f : Fin n → Bool,
    (h → ∃ i j, i < j ∧ f i = true ∧ f j = false) ∧
    (p → ∃ i j, i < j ∧ f i = false ∧ f j = true)

/-- 只计序关系所需的最少事件数。双向都要有时三次已足，固定同一对就不可能。 -/
theorem capacity (h p : Prop) (n : Nat) :
    Supports h p n ↔ ((h ∨ p) → 2 ≤ n) ∧ ((h ∧ p) → 3 ≤ n) := by
  classical
  constructor
  · rintro ⟨f,a,b⟩
    constructor
    · rintro (u|v)
      · obtain ⟨i,j,lt,_⟩ := a u
        omega
      · obtain ⟨i,j,lt,_⟩ := b v
        omega
    · rintro ⟨u,v⟩
      obtain ⟨i,j,lt,x,_⟩ := a u
      obtain ⟨k,l,lt',y,_⟩ := b v
      have ne : i ≠ k := by
        intro e
        rw [e,y] at x
        contradiction
      omega
  · rintro ⟨min,both⟩
    by_cases u : h
    · have m := min (.inl u)
      refine ⟨fun i => decide (i.val = 0 ∨ i.val = 2),?_,?_⟩
      · exact fun _ => ⟨⟨0,by omega⟩,⟨1,by omega⟩,by exact Nat.zero_lt_succ _,rfl,rfl⟩
      · intro v
        have q := both ⟨u,v⟩
        exact ⟨⟨1,by omega⟩,⟨2,by omega⟩,by exact Nat.lt_succ_self _,rfl,rfl⟩
    · refine ⟨fun i => decide (i.val = 1),fun v => (u v).elim,?_⟩
      intro v
      have m := min (.inr v)
      exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,by exact Nat.zero_lt_succ _,rfl,rfl⟩

theorem fixed_pair (h p : Prop) : Supports h p 2 ↔ ¬ (h ∧ p) := by
  rw [capacity]
  simp

/-- 首位记录若属同一未知参数的不同投影，须在同一参数下拼接。 -/
theorem dependence :
    let a : Bool → Option Bool := fun b => if b then some true else none
    let b : Bool → Option Bool := fun u => if u then some false else none
    (∃ i j, FirstAct.pick (a i) (b j) = some false) ∧
    (¬ ∃ i, FirstAct.pick (a i) (b i) = some false) := by
  decide

end Occurrence

namespace Visits

/-- 一条已覆核为全部前件缺一不可的律。h、k 记录已有依据，w 限制可以补交的依据。 -/
def ready {I : Type} (r h s : I → Prop) := ∀ i, r i → h i ∨ s i

def agree {I : Type} (r w h k : I → Prop) :=
  ∀ s : I → Prop, (∀ i, s i → w i) → (ready r h s ↔ ready r k s)

theorem continuation_iff {I : Type} (r w h k : I → Prop) :
    agree r w h k ↔ (¬ ready r h w ∧ ¬ ready r k w) ∨
      (∀ i, r i → (h i ↔ k i)) := by
  classical
  constructor
  · intro ok
    have all := ok w (fun _ => id)
    by_cases yes : ready r h w
    · right
      intro i ri
      let smaller := fun j => w j ∧ j ≠ i
      have drop (p : I → Prop) (v : ready r p w) : ready r p smaller ↔ p i := by
        constructor
        · intro done
          exact (done i ri).resolve_right (fun q => q.2 rfl)
        · intro atI j rj
          by_cases e : j = i
          · exact .inl (e.symm ▸ atI)
          · exact (v j rj).imp_right fun x => ⟨x,e⟩
      exact (drop h yes).symm.trans ((ok smaller (fun _ q => q.1)).trans (drop k (all.mp yes)))
    · exact .inl ⟨yes,yes ∘ all.mpr⟩
  · rintro (⟨a,b⟩|eq) s sub
    · exact ⟨fun f => (a (fun i ri => (f i ri).imp_right (sub i))).elim,
        fun f => (b (fun i ri => (f i ri).imp_right (sub i))).elim⟩
    · exact ⟨fun f i ri => (f i ri).imp_left (eq i ri).mp,
        fun f i ri => (f i ri).imp_left (eq i ri).mpr⟩

/-- 直接定位旧批的诊次与行动分支。保留原表中的原脉、原恶寒及处置后条件。 -/
def rows (rs : List SHCore.Branch) (line : Nat) :=
  (rs.filter fun r => r.line == line).map (fun r => (r.groups,r.claim))

theorem old_guards :
    rows SH06A.readings 327 =
      [([["太阳病"],["先发汗不解"],["复下"],["脉浮"]],"不愈，宜桂枝汤")] ∧
    rows SH06B.readings 357 = [([["下后"],["复发汗"]],"振寒，脉微细")] ∧
    rows SH06C.readings 475 =
      [([["太阳病"],["先下不愈"],["复发汗"]],"表里俱虚致冒"),
       ([["冒家"],["汗出"]],"自愈"),([["冒家"],["汗出"],["表和"],["里未和"]],"然后复下")] ∧
    rows SH07B.readings 704 =
      [([["伤寒大下后"],["复发汗"],["心下痞"],["恶寒"]],"不可攻痞，先解表"),
       ([["伤寒大下后"],["复发汗"],["心下痞"],["原恶寒"],["已解表"],["表解"]],"乃可攻痞")] ∧
    rows SH08C.readings 841 =
      [([["阳明"],["谵语"],["潮热"],["脉滑疾"]],"小承气汤"),
       ([["阳明"],["谵语"],["潮热"],["脉滑疾"],["已服一升"],["转气"]],"更服"),
       ([["阳明"],["谵语"],["潮热"],["脉滑疾"],["已服一升"],["不转气"]],"勿更与"),
       ([["阳明"],["谵语"],["潮热"],["原脉滑疾"],["已服承气汤"],["明日不大便"],["脉反微涩"]],"不可更与")] :=
  by decide

/-- 按已给足的前件，只投影四组建议和禁令。同次建议与禁令相斥为额外条件。
    用药名、剂次、被问的决定及人各自是否同指，均由行动对象 A 的等同性体现。 -/
def Coexist {A : Type} (yes no : A → Prop) :=
  ∃ advice forbid : A → Prop, (∀ a, yes a → advice a) ∧ (∀ a, no a → forbid a) ∧
    (∀ a, advice a → ¬ forbid a)

theorem coexist_iff {A : Type} (yes no : A → Prop) :
    Coexist yes no ↔ ∀ a, yes a → ¬no a := by
  constructor
  · rintro ⟨_,_,u,v,disj⟩ a p q
    exact disj a (u a p) (v a q)
  · exact fun h => ⟨yes,no,fun _ => id,fun _ => id,h⟩

/-- 214 条已服一升与次日，213 条一服谵语止。后两支按有无完整前件分别启用，
    不把“承气汤”自动补为“小承气汤”。 -/
theorem repeat_iff {A : Type} (now tomorrow other : A) (turn later stop : Prop) :
    Coexist (fun a => turn ∧ a = now)
      (fun a => (¬turn ∧ a = now) ∨ (later ∧ a = tomorrow) ∨ (stop ∧ a = other)) ↔
    (turn → (later → now ≠ tomorrow) ∧ (stop → now ≠ other)) := by
  rw [coexist_iff]
  constructor
  · intro h t
    exact ⟨fun l eq => h now ⟨t,rfl⟩ (.inr (.inl ⟨l,eq⟩)),
      fun z eq => h now ⟨t,rfl⟩ (.inr (.inr ⟨z,eq⟩))⟩
  · rintro h _ ⟨t,rfl⟩ (⟨f,_⟩|⟨l,e⟩|⟨z,e⟩)
    · exact f t
    · exact (h t).1 l e
    · exact (h t).2 z e

/-- 第 164 条两组完整前件可落在不同节点。若同指到同次表解观察，前后两值互斥。 -/
theorem two_visits {T : Type} (before after : T) :
    (∃ clear : T → Prop, ¬clear before ∧ clear after) ↔ before ≠ after :=
  ⟨fun ⟨_,u,v⟩ e => u (e.symm ▸ v),fun ne => ⟨(· = after),ne,rfl⟩⟩

/-- 《伤寒论》147 条与《金匮》附方的复服段。一个条件是汗出，
    另一个是“复服汗出”整项。是否把反应读回观察，须单独提出。 -/
def Response (repeatDose sweat readBack outcome : Prop) :=
  (repeatDose → readBack → sweat) ∧ (repeatDose → sweat → outcome)

theorem response_iff (r b : Prop) :
    (∀ s q, Response r s b q → q) ↔ r ∧ b := by
  constructor
  · intro h
    exact h (r ∧ b) (r ∧ b) ⟨And.intro, fun _ => id⟩
  · rintro ⟨x,y⟩ _ _ ⟨a,c⟩
    exact c x (a x y)

theorem response_open :
    Response True True False True ∧ Response True False False False ∧
    Response True True True True := by
  simp [Response]

end Visits

namespace Policy

variable {I X : Type} (hit : I → X → Prop) (first : I → Bool) (take : I → Prop)

/-- 同一份旧解释可以命中多处。只保留旧解释和位置，恰须同位的命中段同向。
    一个实作位与两个次序位由同一判据处理。 -/
private theorem assign_iff {K : Type} (slot : I → K) :
    (∃ f : X → K → Bool, ∀ i, take i → ∀ x, hit i x → f x (slot i) = first i) ↔
    ∀ i j, take i → take j → first i ≠ first j →
      (∃ x, hit i x ∧ hit j x) → slot i ≠ slot j := by
  have rule := Core.recover_iff (fun z : I × X => take z.1 ∧ hit z.1 z.2)
    (fun z => (z.2,slot z.1)) (fun z => first z.1)
  refine Iff.trans ?_ (rule.trans ?_)
  · exact ⟨fun ⟨f,h⟩ => ⟨Function.uncurry f,fun ⟨i,x⟩ k => h i k.1 x k.2⟩,
      fun ⟨f,h⟩ => ⟨Function.curry f,fun i a x b => h (i,x) ⟨a,b⟩⟩⟩
  · constructor
    · rintro h i j a b ne ⟨x,u,v⟩ e
      exact ne (h (i,x) (j,x) ⟨a,u⟩ ⟨b,v⟩ (Prod.ext rfl e))
    · rintro h ⟨i,x⟩ ⟨j,y⟩ ⟨a,u⟩ ⟨b,v⟩ e
      obtain ⟨rfl,k⟩ := Prod.mk.inj e
      exact Classical.byContradiction fun ne => h i j a b ne ⟨x,u,v⟩ k

/-- 对整个输入域一次选定哪些原段同指。保留其他量和原定次序，补入实作与评价。 -/
def Extends (plan : X → Bool) :=
  ∃ actual reversed : X → Bool, (∀ x, reversed x = (plan x ^^ actual x)) ∧
    ∀ i, take i → ∀ x, hit i x → actual x = first i

theorem extend_iff (plan : X → Bool) :
    Extends hit first take plan ↔
      ∀ i j, take i → take j → first i ≠ first j → ¬∃ x, hit i x ∧ hit j x := by
  have one := assign_iff hit first take (fun _ => ())
  simp only [ne_eq,not_true_eq_false] at one
  refine Iff.trans ?_ one
  constructor
  · exact fun ⟨f,_,_,h⟩ => ⟨fun x _ => f x,h⟩
  · exact fun ⟨f,h⟩ => ⟨fun x => f x (),fun x => plan x ^^ f x (),fun _ => rfl,h⟩

/-- 在相反方向能共见，唯有双方均属指定三处才因渴与不渴排除时，
    一切可取的策略都包含于某个单向组或这组例外。 -/
theorem frontier (plan : X → Bool) (special : I → Prop)
    (pairs : ∀ i j, first i ≠ first j →
      ((∃ x, hit i x ∧ hit j x) ↔ ¬(special i ∧ special j))) :
    Extends hit first take plan ↔
      (∃ d, ∀ i, take i → first i = d) ∨ (∀ i, take i → special i) := by
  classical
  rw [extend_iff]
  constructor
  · intro ok
    by_cases spare : ∃ i, take i ∧ ¬special i
    · obtain ⟨i,a,ns⟩ := spare
      left
      refine ⟨first i,fun j b => ?_⟩
      apply Classical.byContradiction
      intro ne
      exact ok j i b a ne ((pairs j i ne).mpr fun t => ns t.2)
    · exact .inr fun i a => Classical.byContradiction fun u => spare ⟨i,a,u⟩
  · rintro (⟨_,eq⟩|ex) i j a b ne e
    · exact ne ((eq i a).trans (eq j b).symm)
    · exact (pairs i j ne).mp e ⟨ex i a,ex j b⟩

/-- 若还须原样保留独立给出的实作位，任何有反向见证的对应都不能无条件加入。 -/
theorem explicit (actual : X → Bool)
    (reverse : ∀ i, ∃ x, hit i x ∧ actual x ≠ first i) :
    (∀ i, take i → ∀ x, hit i x → actual x = first i) ↔ ∀ i, ¬ take i := by
  constructor
  · intro ok i a
    obtain ⟨x,b,ne⟩ := reverse i
    exact ne (ok i a x b)
  · exact fun no i a => (no i a).elim

/-- 只保留相对先后，若每个方向各有一处能与全部反向前件同时给出，
    两个次序位置够用，而且除了改名，唯一可行的分法就是按方向分组。
    位置只存关系的值，不据此认定处置事件同一。 -/
theorem two_slots (slot : I → Bool)
    (hub : ∀ d, ∃ i, first i = d ∧ ∀ j, first j ≠ d → ∃ x, hit i x ∧ hit j x) :
    (∃ value : X → Bool → Bool, ∀ i x, hit i x → value x (slot i) = first i) ↔
      ∃ flip : Bool, ∀ i, slot i = (first i ^^ flip) := by
  have test := assign_iff hit first (fun _ => True) slot
  simp only [true_implies] at test
  rw [test]
  constructor
  · intro disjoint
    obtain ⟨a,ha,u⟩ := hub false
    obtain ⟨b,hb,w⟩ := hub true
    have diff := disjoint a b (by simp [ha,hb]) (u b (by simp [hb]))
    refine ⟨slot a,fun i => ?_⟩
    cases e : first i
    · have n := disjoint b i (by simp [hb,e]) (w i (by simp [e]))
      exact (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → c = (false ^^ a)) _ _ _ diff n
    · have n := disjoint a i (by simp [ha,e]) (u i (by simp [e]))
      exact (by decide : ∀ a c : Bool, a ≠ c → c = (true ^^ a)) _ _ n
  · rintro ⟨f,eq⟩ i j ne _
    rw [eq i,eq j]
    cases f <;> simp [ne]

end Policy
end MedicalHarness.Unified.ActionSequence
