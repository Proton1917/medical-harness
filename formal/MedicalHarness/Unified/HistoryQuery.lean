import MedicalHarness.Unified.EventClock

/-! 同诊用原有有号规则与真析取。跨诊对应须事先核定。
    在满足条件的整条病程上试加一组读数，允许一方回查另一方的同一次观察。 -/
namespace MedicalHarness.Unified.HistoryQuery
open MedicalHarness.Global MedicalHarness.Global.Joint MedicalHarness.Global.Solver

abbrev State := Int → Prop
abbrev Table (I : Type) := I → State
abbrev Wire (I : Type) := I → Int → I → Int → Prop

variable {I Q : Type}
variable (rules : List (Law Int)) (options : List Options.Choice)

/-- 除必得项外，只保留在原模型中确有、且未被阻挡的析取成员。
    故即使问项指定某成员的反面或两面均不取，也不必另加不相容的候选。 -/
def trim (given m : State) : State := fun a =>
  Derived (· ∈ rules) given a ∨
  ∃ o ∈ options, ∃ b, (a,b) ∈ o.members ∧ m a ∧ ¬m b

def Guarded := ∀ r ∈ rules, ∀ o ∈ options, ∀ p ∈ o.members,
  p.1 ∈ r.needs → p.2 ∈ r.needs

def Outside (x : Int) := ∀ o ∈ options, ∀ p ∈ o.members, p.1 ≠ x

theorem trim_exact (safe : Guarded rules options) (given m : State)
    (old : Derivations.Model rules options given m) :
    let v := trim rules options given m
    Derivations.Model rules options given v ∧ (∀ a, v a → m a) ∧
    ∀ a, Outside options a → (v a ↔ Derived (· ∈ rules) given a) := by
  have cut := EventClock.trim_model old
    (fun a => ∃ o ∈ options, ∃ b, (a,b) ∈ o.members ∧ m a ∧ ¬m b)
    (fun _ ⟨_,_,_,_,h,_⟩ => h)
    (fun r hr _ _ _ body x hx ⟨o,ho,b,hb,_,off⟩ =>
      False.elim (off (body b (safe r hr o ho (x,b) hb hx))))
    (fun o ho p hp y n => ⟨o,ho,p.2,hp,y,n⟩)
  refine ⟨cut.1,cut.2,fun a outside => ⟨?_,Or.inl⟩⟩
  exact fun h => h.resolve_right fun ⟨o,ho,b,hb,_⟩ => outside o ho (a,b) hb rfl

variable (wire : Wire I) (given : Table I)

def Sent (m : Table I) : Prop :=
  ∀ i a j b, wire i a j b → m i a → m j b

def close (seed : Table I) : Table I := fun i => Derived (· ∈ rules) (seed i)

/-- 同一事件、同一读法下无条件的新增事实可放入第零轮。
    每轮只收上一轮有证明的传递项。 -/
def seeds : Nat → Table I
  | 0 => given
  | n+1 => fun j b => seeds n j b ∨
      ∃ i a, wire i a j b ∧ close rules (seeds n) i a

theorem seeds_keep (n : Nat) (i : I) (a : Int) (h : given i a) :
    seeds rules wire given n i a := by
  induction n with
  | zero => exact h
  | succ _ ih => exact Or.inl ih

def Fits (m : Table I) :=
  (∀ i, Derivations.Model rules options (given i) (m i)) ∧ Sent wire m

/-- 所有中间轮次均由同一个全解支持。循环同指本身不提供起点。 -/
theorem necessary (n : Nat) {m : Table I} (h : Fits rules options wire given m) :
    ∀ i, Derivations.Model rules options (seeds rules wire given n i) (m i) := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    intro i
    obtain ⟨⟨base,obey⟩,rest⟩ := ih i
    refine ⟨⟨?_,obey⟩,rest⟩
    rintro b (hb|⟨j,a,w,d⟩)
    · exact base b hb
    · exact h.2 j a i b w (least (ih j).1 d)

/-- 只要传递已稳定，就可把联合日历、处置史等条件只验在同一张闭包表上。
    保留固定公共量靠逐列给定相同取值并排除额外取值。
    ok 用来排除额外共用值、错误绑定或本次试验中必须不取的有号项。 -/
theorem history_iff (n : Nat)
    (safe : Guarded rules options)
    (source : ∀ i a j b, wire i a j b → Outside options a)
    (sent : Sent wire (close rules (seeds rules wire given n)))
    (ok : I → State → Prop) (date : Table I → Prop)
    (down : ∀ i m v, ok i m → (∀ a, v a → m a) → ok i v)
    (weaken : ∀ m v, date m → (∀ i a, Outside options a → v i a → m i a) → date v) :
    (∃ m, Fits rules options wire given m ∧ (∀ i, ok i (m i)) ∧ date m) ↔
    (∀ i, ∃ m, Derivations.Model rules options (seeds rules wire given n i) m ∧ ok i m) ∧
      date (close rules (seeds rules wire given n)) := by
  let s := seeds rules wire given n
  rw [← Core.fixed (fun i m => Derivations.Model rules options (s i) m ∧ ok i m)]
  constructor
  · rintro ⟨m,h,g,time⟩
    have support := necessary rules options wire given n h
    exact ⟨⟨m,fun i => ⟨support i,g i⟩⟩,
      weaken m _ time (fun i _ _ d => least (support i).1 d)⟩
  · rintro ⟨⟨m,chosen⟩,time⟩
    let v := fun i => trim rules options (s i) (m i)
    have good := fun i => trim_exact rules options safe (s i) (m i) (chosen i).1
    refine ⟨v,⟨?_,?_⟩,?_,?_⟩
    · intro i
      have fit := (good i).1
      exact ⟨⟨fun a h => fit.1.1 a (seeds_keep rules wire given n i a h),fit.1.2⟩,fit.2⟩
    · intro i a j b edge yes
      exact Or.inl (sent i a j b edge (((good i).2.2 a (source i a j b edge)).mp yes))
    · exact fun i => down i (m i) (v i) (chosen i).2 (good i).2.1
    · exact weaken _ v time (fun i a outside => ((good i).2.2 a outside).mp)

variable (ask : Q → I × Int) (answers : Q → Option Bool)

/-- 问项的位置可以跨诊，也可以重复。均不取只限制该模型的两项，
    保留未提及的其余有号项。 -/
def add : Table I := fun i a => given i a ∨
  ∃ q b, answers q = some b ∧ (ask q).1 = i ∧
    (if b then (ask q).2 else -(ask q).2) = a

def unmarked (i : I) (m : State) := ∀ q, answers q = none → (ask q).1 = i →
  ¬m (ask q).2 ∧ ¬m (-(ask q).2)

def reads (m : Table I) := ∀ q, match answers q with
  | some true => m (ask q).1 (ask q).2
  | some false => m (ask q).1 (-(ask q).2)
  | none => ¬m (ask q).1 (ask q).2 ∧ ¬m (ask q).1 (-(ask q).2)

theorem query_iff (m : Table I) :
    Fits rules options wire given m ∧ reads ask answers m ↔
    Fits rules options wire (add given ask answers) m ∧ ∀ i, unmarked ask answers i (m i) := by
  constructor
  · rintro ⟨⟨all,h⟩,read⟩
    refine ⟨⟨?_,h⟩,?_⟩
    · intro i
      obtain ⟨⟨base,law⟩,rest⟩ := all i
      refine ⟨⟨?_,law⟩,rest⟩
      rintro a (ha|⟨q,b,hq,rfl,rfl⟩)
      · exact base _ ha
      · cases b <;> simpa [hq] using read q
    · rintro _ q hq rfl
      simpa [hq] using read q
  · rintro ⟨⟨all,h⟩,empty⟩
    refine ⟨⟨?_,h⟩,?_⟩
    · intro i
      have old := all i
      exact ⟨⟨fun a ha => old.1.1 _ (Or.inl ha),old.1.2⟩,old.2⟩
    · intro q
      have entry := (all (ask q).1).1.1
      cases e : answers q with
      | none => exact empty _ q e rfl
      | some b =>
        cases b
        · exact entry _ (Or.inr ⟨q,false,e,rfl,rfl⟩)
        · exact entry _ (Or.inr ⟨q,true,e,rfl,rfl⟩)

/-- 第一诊的脉名和复诊的禁令。下后、身重、心悸固定为真，仅检验
    该条的正向蕴涵。两个坐标逐个均可任取，联合时恰除去两组。 -/
def pair (pulse ban : Option Bool) := pulse = some true → ban = some true

theorem pair_loss :
    (∀ a, ∃ b, pair a b) ∧ (∀ b, ∃ a, pair a b) ∧
    ∀ a b, ¬pair a b ↔ a = some true ∧ (b = some false ∨ b = none) := by
  refine ⟨fun _ => ⟨some true,fun _ => rfl⟩,fun _ => ⟨none,by simp [pair]⟩,?_⟩
  intro a b
  cases b with
  | none => simp [pair]
  | some b => cases b <;> simp [pair]

end MedicalHarness.Unified.HistoryQuery

/-! 一次处置的日期未定。先为整段病史选一次日期，再回答全部续诊。
    窗内强制指定读数，窗外允许全部读数。日位和读数的类型任意。
    只要求候选窗族有限，不要求每个窗或日位域有限。 -/
namespace MedicalHarness.Unified.HistoryQuery.Windows

variable {D B : Type}

def Inside (u v : D → Prop) := ∀ d, u d → v d

def minimal (s : List (D → Prop)) (u : D → Prop) :=
  u ∈ s ∧ ∀ v ∈ s, Inside v u → Inside u v

def fits (forced : B) (u : D → Prop) (trace : List (D × B)) :=
  ∀ a ∈ trace, u a.1 → a.2 = forced

def joint (forced : B) (s : List (D → Prop)) (trace : List (D × B)) :=
  ∃ u ∈ s, fits forced u trace

private theorem below {s : List (D → Prop)} {u : D → Prop}
    (h : ∃ v ∈ s, Inside v u) : ∃ w, minimal s w ∧ Inside w u := by
  induction s with
  | nil => simp at h
  | cons v s ih =>
    by_cases hit : ∃ w ∈ s, Inside w u
    · obtain ⟨w,⟨hw,least⟩,sub⟩ := ih hit
      by_cases smaller : Inside v w
      · refine ⟨v,⟨by simp,?_⟩,fun d a => sub d (smaller d a)⟩
        intro z hz zv
        rcases List.mem_cons.mp hz with rfl | tail
        · exact zv
        · exact fun d a => least z tail (fun i b => smaller i (zv i b)) d (smaller d a)
      · refine ⟨w,⟨List.mem_cons_of_mem _ hw,?_⟩,sub⟩
        intro z hz zw
        rcases List.mem_cons.mp hz with rfl | tail
        · exact False.elim (smaller zw)
        · exact least z tail zw
    · obtain ⟨w,hw,sub⟩ := h
      rcases List.mem_cons.mp hw with rfl | tail
      · refine ⟨w,⟨by simp,?_⟩,sub⟩
        intro z hz zw
        rcases List.mem_cons.mp hz with rfl | mem
        · exact zw
        · exact False.elim (hit ⟨z,mem,fun i a => sub i (zw i a)⟩)
      · exact False.elim (hit ⟨w,tail,sub⟩)

/-- 包含较少的窗允许较多的联合答案，可直接舍去所有非极小候选。 -/
theorem joint_iff (forced : B) (s : List (D → Prop)) (trace : List (D × B)) :
    joint forced s trace ↔ ∃ u, minimal s u ∧ fits forced u trace := by
  constructor
  · rintro ⟨v,hv,ok⟩
    obtain ⟨u,m,sub⟩ := below (s := s) (u := v) ⟨v,hv,fun _ a => a⟩
    exact ⟨u,m,fun a h b => ok a h (sub _ b)⟩
  · rintro ⟨u,m,ok⟩
    exact ⟨u,m.1,ok⟩

/-- 若另一族没有一窗包含在 u 中，每一候选都能指出一个 u 以外的日位。
    在所选各日同问一个非强制读数，合问即分开。 -/
private theorem probe {forced other : B} (ne : other ≠ forced)
    (u : D → Prop) (s : List (D → Prop)) (miss : ¬∃ v ∈ s, Inside v u) :
    ∃ t, t.length ≤ s.length ∧ fits forced u t ∧ ¬joint forced s t := by
  induction s with
  | nil => exact ⟨[],by simp [fits,joint]⟩
  | cons v s ih =>
    obtain ⟨tail,bound,yes,no⟩ := ih (fun ⟨w,h,q⟩ => miss ⟨w,List.mem_cons_of_mem _ h,q⟩)
    have point : ∃ d, v d ∧ ¬u d := by
      apply Classical.byContradiction
      intro absent
      exact miss ⟨v,by simp,fun d h => Classical.byContradiction fun n => absent ⟨d,h,n⟩⟩
    obtain ⟨d,vd,ud⟩ := point
    refine ⟨(d,other)::tail, Nat.succ_le_succ bound, ?_, ?_⟩
    · intro a h q
      rcases List.mem_cons.mp h with rfl | mem
      · exact False.elim (ud q)
      · exact yes a mem q
    · rintro ⟨w,h,ok⟩
      rcases List.mem_cons.mp h with rfl | mem
      · exact ne (ok (d,other) (by simp) vd)
      · exact no ⟨w,mem,fun a ha => ok a (List.mem_cons_of_mem _ ha)⟩

private theorem transfer {forced other : B} (ne : other ≠ forced)
    {s t : List (D → Prop)} (same : joint forced s = joint forced t)
    {u : D → Prop} (m : minimal s u) : minimal t u := by
  have cover {a b : List (D → Prop)} (eq : joint forced a = joint forced b)
      (w) (hw : w ∈ a) : ∃ v ∈ b, Inside v w := by
    apply Classical.byContradiction
    intro miss
    obtain ⟨q,_,ok,no⟩ := probe ne w b miss
    exact no (eq ▸ (show joint forced a q from ⟨w,hw,ok⟩))
  have least : ∀ v ∈ t, Inside v u → Inside u v := by
    intro v hv vu
    obtain ⟨w,hw,wv⟩ := cover same.symm v hv
    exact fun d a => wv d (m.2 w hw (fun i b => vu i (wv i b)) d a)
  obtain ⟨v,hv,vu⟩ := cover same u m.1
  have eq : v = u := funext fun d => propext ⟨vu d,least v hv vu d⟩
  exact ⟨eq ▸ hv,least⟩

/-- 只要有一个可用的非强制读数，允许的全部有限续诊串恰能恢复极小窗族。 -/
theorem same_iff {forced other : B} (ne : other ≠ forced) (s t : List (D → Prop)) :
    joint forced s = joint forced t ↔ minimal s = minimal t := by
  constructor
  · intro eq
    exact funext fun _ => propext ⟨transfer ne eq,transfer ne eq.symm⟩
  · intro eq
    funext trace
    exact propext (by rw [joint_iff,joint_iff,eq])

/-- 任意有限串都可以逐诊另选日期再拼合，恰须有一个候选窗包含在所有候选窗中。
    若不满足，至多与候选数相同的诊次就能暴露差别。空串也查有无可选日期。 -/
theorem split_iff {forced other : B} (ne : other ≠ forced) (s : List (D → Prop)) :
    (∀ t, joint forced s t ↔ ∀ a ∈ t, joint forced s [a]) ↔
    ∃ u ∈ s, ∀ v ∈ s, Inside u v := by
  constructor
  · intro all
    obtain ⟨base,hb,_⟩ := (all []).mpr (by simp)
    let common := fun d => ∀ v ∈ s, v d
    have found : ∃ u ∈ s, Inside u common := by
      apply Classical.byContradiction
      intro miss
      obtain ⟨t,_,ok,no⟩ := probe ne common s miss
      apply no
      apply (all t).mpr
      intro a ha
      apply Classical.byContradiction
      intro fail
      have always : common a.1 := by
        intro v hv
        apply Classical.byContradiction
        intro off
        exact fail ⟨v,hv,by simp [fits,off]⟩
      have yes := ok a ha always
      exact fail ⟨base,hb,by simp [fits,yes]⟩
    obtain ⟨u,hu,sub⟩ := found
    exact ⟨u,hu,fun v hv d h => sub d h v hv⟩
  · rintro ⟨u,hu,sub⟩ t
    constructor
    · rintro ⟨v,hv,ok⟩ a ha
      exact ⟨v,hv,by simpa [fits] using ok a ha⟩
    · intro one
      refine ⟨u,hu,?_⟩
      intro a ha ua
      obtain ⟨v,hv,ok⟩ := one a ha
      exact ok a (by simp) (sub v hv _ ua)

/-- 病史、整段共用的一次日期选择和有日期的后诊读数。 -/
def legal {H R : Type} (dates : H → List R) (window : H → R → D → Prop)
    (forced : B) (x : H × R × List (D × B)) :=
  x.2.1 ∈ dates x.1 ∧ fits forced (window x.1 x.2.1) x.2.2

/-- 对原病史追加任意检验时，编码保真恰须同码有相同的极小窗族。
    与通用判据一样，比较在有可行解释的病史上进行。 -/
theorem context_iff {H R C : Type} (dates : H → List R) (window : H → R → D → Prop)
    {forced other : B} (ne : other ≠ forced) (code : H → C) :
    Core.Keeps (legal dates window forced) Prod.fst (fun x => x.2.2) code ↔
    Core.Determines (Core.image (legal dates window forced) Prod.fst) code
      (fun h => minimal ((dates h).map (window h))) := by
  have read : Core.answers (legal dates window forced) Prod.fst (fun x => x.2.2) =
      fun h => joint forced ((dates h).map (window h)) := by
    funext h q
    apply propext
    constructor
    · rintro ⟨⟨i,r,t⟩,⟨hr,ok⟩,rfl,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,ok⟩
    · rintro ⟨u,hu,ok⟩
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
      exact ⟨⟨h,r,q⟩,⟨hr,ok⟩,rfl,rfl⟩
  rw [Core.context_iff,read]
  exact ⟨fun h i j a b e => (same_iff ne _ _).mp (h i j a b e),
    fun h i j a b e => (same_iff ne _ _).mpr (h i j a b e)⟩

/-- 《温病条辨》中焦十六只取下后二、三日窗，其余前件已齐。
    日期差可为零或二，与确定为四逐诊同答，但次日和后日合问不同。 -/
theorem two_visits {forced other : B} (ne : other ≠ forced) :
    let win := fun r d : Nat => r+d = 2 ∨ r+d = 3
    let s := [win 0,win 2]
    let t := [win 4]
    (∀ a, joint forced s [a] ↔ joint forced t [a]) ∧
    ¬ joint forced s [(1,other),(2,other)] ∧ joint forced t [(1,other),(2,other)] := by
  simp [joint,fits,ne]
  omega

end MedicalHarness.Unified.HistoryQuery.Windows

/-! 《吴鞠通医案》卷一〈风温〉首案有诊期，未明记起病日。
    另问三书的纯日标，不转入相应病种、症候或治法。 -/
namespace MedicalHarness.Unified.HistoryQuery.Onset
open MedicalHarness.Global MedicalHarness.Global.Interpretation.TemporalDomains
open MedicalHarness.Global.Books.SH.Courses

variable (day : Event → Nat)

def hit (o : Nat) (e : Event) (lo hi : Nat) :=
  ∃ n, ordinal day o e n ∧ within ⟨lo,some hi⟩ n

theorem hit_iff (o : Nat) (e : Event) (lo hi : Nat) :
    hit day o e lo hi ↔ o ≤ day e ∧ o + lo ≤ day e + 1 ∧ day e + 1 ≤ o + hi := by
  simp [hit,ordinal,within]
  constructor
  · rintro ⟨n,h⟩
    omega
  · intro h
    exact ⟨day e + 1 - o,by omega⟩

local instance (o : Nat) (e : Event) (lo hi : Nat) : Decidable (hit day o e lo hi) :=
  decidable_of_iff' _ (hit_iff day o e lo hi)

/-- 初六为首诊，日位可整体平移。初七、初八、初九均属同一次发作。 -/
def dates (f x y z : Event) (k : Nat) :=
  day f = k + 6 ∧ Event.DayGap day f x 1 ∧ Event.DayGap day f y 2 ∧ Event.DayGap day f z 3

/-- 诊号按 F1、F4、F7、F10、F13 对照本案日期。末诊不参与三问。 -/
theorem dates_possible (ep : Episode) (k : Nat) :
    ∃ d, dates d ⟨ep,1⟩ ⟨ep,4⟩ ⟨ep,7⟩ ⟨ep,10⟩ k ∧ d ⟨ep,13⟩ = k + 10 := by
  let d := fun e : Event => match e.occurrence with
    | 1 => k+6
    | 4 => k+7
    | 7 => k+8
    | 10 => k+9
    | 13 => k+10
    | _ => 0
  exact ⟨d,⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,rfl⟩

/-- F4 问 JG03.4@2（41274），F7 问 SW31.7@10（5584），F10 问 SH03.24@1（34861）。
    三问共用同一个起病日 o，起病当天为第一日。 -/
def answers (x y z : Event) (o : Nat) :=
  (decide (hit day o x 4 5), decide (hit day o y 6 6), decide (hit day o z 5 6))

/-- 未给证的一问不限制日期。日历上可定的真值仍可未记。 -/
def admits (f x y z : Event) (a b c : Option Bool) :=
  ∃ o, o ≤ day f ∧ Completes a (answers day x y z o).1 ∧
    Completes b (answers day x y z o).2.1 ∧ Completes c (answers day x y z o).2.2

variable {day} {f x y z : Event} {k : Nat}

theorem projection (h : dates day f x y z k) :
    ExactProjection (fun r => r.2.1 = (r.1 && !r.2.2)) (· ≤ day f) (answers day x y z) := by
  obtain ⟨hf,⟨_,hx⟩,⟨_,hy⟩,⟨_,hz⟩⟩ := h
  apply Core.projection
  · intro o _
    rw [Bool.eq_iff_iff]
    simp [answers,Bool.eq_false_iff,hit_iff]
    omega
  · rintro ⟨a,b,c⟩ hb
    change b = (a && !c) at hb
    subst b
    cases a <;> cases c
    · exact ⟨k+2,by omega,by simp [answers,Bool.eq_false_iff,hit_iff]; omega⟩
    · exact ⟨k+5,by omega,by simp [answers,Bool.eq_false_iff,hit_iff]; omega⟩
    · exact ⟨k+3,by omega,by simp [answers,Bool.eq_false_iff,hit_iff]; omega⟩
    · exact ⟨k+4,by omega,by simp [answers,Bool.eq_false_iff,hit_iff]; omega⟩

theorem signed_iff (h : dates day f x y z k) (a b c : Option Bool) :
    admits day f x y z a b c ↔
    ∃ u v : Bool, Completes a u ∧ Completes b (u && !v) ∧ Completes c v := by
  refine (projection_reachable (projection h)
    (fun r => Completes a r.1 ∧ Completes b r.2.1 ∧ Completes c r.2.2)).symm.trans ?_
  constructor
  · rintro ⟨⟨u,w,v⟩,hw,p,q,r⟩
    change w = (u && !v) at hw
    exact ⟨u,v,p,hw ▸ q,r⟩
  · exact fun ⟨u,v,m⟩ => ⟨⟨u,u && !v,v⟩,rfl,m⟩

/-- 逐对可行而三者不可合的恰为 +−−。三问均给证时，首末两问决定第二问。 -/
theorem amalgamation (h : dates day f x y z k) :
    let ok := admits day f x y z
    (∀ a b c, (ok a b none ∧ ok a none c ∧ ok none b c ∧ ¬ok a b c) ↔
      a = some true ∧ b = some false ∧ c = some false) ∧
    (∀ a b c, ok (some a) (some b) (some c) ↔ b = (a && !c)) := by
  dsimp only
  simp [signed_iff h,completes_iff,Option.forall,Bool.forall_bool,Bool.exists_bool]

end MedicalHarness.Unified.HistoryQuery.Onset
