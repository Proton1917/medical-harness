import MedicalHarness.Global.Interpretation.Regions
import MedicalHarness.Unified.Core
import MedicalHarness.Global.Books.LS.Classes
import MedicalHarness.Studies.NJ30
import MedicalHarness.Studies.NJ48
import MedicalHarness.Studies.NJ57
import MedicalHarness.Studies.Passages

/-! 十六难假例中的肯否、补证与联合关系。五色、五音、所欲及寸口分开取证。
    以下关系只用于文内设例。共用的词义与诊次须先核对，不从归属倒填所见。 -/
namespace MedicalHarness.Unified.FourExams

open MedicalHarness.Global MedicalHarness.Global.Interpretation.Regions
open MedicalHarness.Studies MedicalHarness.Studies.NJCore

/-! 本地表的接点。色、臭、味、声、液全列对读。 -/

def columns (adopt : Bool) : List Terms :=
  (List.range 5).map fun j =>
    ((NJ30.features.take 5).zipIdx).map fun (r,i) =>
      if adopt && i == 4 && j == 2 then "咸" else r.2[j]?.getD ""

theorem transpose :
    columns true = NJ48.attributes.map List.tail ∧
    (columns false)[2]? = some ["酸","苦","甘","辛","碱"] ∧
    (columns false).set 2 ["酸","苦","甘","辛","咸"] = columns true ∧
    (columns true).all (fun row => decide row.Nodup) = true ∧
    (NJ30.features.take 5).map Prod.fst = [["肝"],["心"],["脾"],["肺"],["肾"]] := by
  decide

theorem sources :
    (NJ57.methods.take 4).map Prod.snd =
      [["神","五色"],["圣","五音"],["工","所欲五味","病起所在"],["巧","寸口虚实","脏腑"]] ∧
    (NJ16.patterns.map fun p => p.tail.length) = [9,8,13,8,9] ∧
    (NJ16.patterns.all fun p => decide p.Nodup) = true ∧
    NJ16.patterns[1]? = some ["心脉","面赤","口干","喜笑","脐上动气","按之牢若痛",
      "烦心","心痛","掌中热而啘"] ∧
    (NJ48.heart.map fun p => p.2.getLast?) =
      [some "浮大弦",some "浮大散",some "浮大缓",some "浮大涩",some "沉濡大"] := by
  decide

/-! 四十九难固定假令心病，逐支抽取一个标志和末列脉名。恶焦臭取正文。
    标志分属不同方法。该列没有被解释为人人实见，也不把病名当作问诊项。 -/
def markers : Terms := ["赤","恶焦臭","喜苦味","谵言妄语","汗出不可止"]

def remaining (denied : Terms) : List Terms :=
  ((NJ48.heart.zip markers).filter fun pair => !denied.contains pair.2).map fun pair => pair.1.1

theorem cause_columns :
    markers.length = NJ48.heart.length ∧ markers.Nodup ∧
    (NJ48.heart.map fun r => r.2.getLast?).Nodup ∧
    ((NJ48.heart.zip markers).all fun pair =>
      (applyTable NJ48.causes ("正文" :: pair.1.1)).contains pair.2) = true ∧
    remaining ["赤","谵言妄语","喜苦味"] = [["心病","伤暑"],["心病","中湿"]] ∧
    remaining ["赤","谵言妄语","喜苦味","恶焦臭"] = [["心病","中湿"]] ∧
    remaining ["赤","谵言妄语","喜苦味","汗出不可止"] = [["心病","伤暑"]] := by
  decide

/-- 各个候选只要求自己明列的现象。要求哪些「当」必然实见须另定。
    只列正向要求时，全容许状态取不在明否集中的所有现象即可。 -/
theorem candidates {C A : Type} (need : C → A → Prop) (e : Evidence A) (c : C) :
    (∃ x, e.Fits x ∧ Included (need c) x) ↔
      Disjoint e.negative e.positive ∧ Disjoint e.negative (need c) := by
  constructor
  · rintro ⟨x,fit,req⟩
    exact ⟨(evidence_possible e).mp ⟨x,fit⟩,fun i a b => fit.2 i a (req i b)⟩
  · exact fun h => ⟨fun i => ¬e.negative i,⟨fun i a b => h.1 i b a,fun _ a b => b a⟩,
      fun i a b => h.2 i b a⟩

theorem no_inverse {C A : Type} (need : C → A → Prop) (f : (A → Prop) → C)
    (decode : ∀ c x, Included (need c) x → f x = c) (a b : C) : a = b :=
  (decode a (fun _ => True) (fun _ _ => trivial)).symm.trans
    (decode b (fun _ => True) (fun _ _ => trivial))

/-- 若再试设恰一标志为真且逐支相应，能辨别五支等价于未问的标志至多一项。 -/
theorem exclusive_checks {C : Type} (ask : C → Prop) :
    (∀ a b : C, (∀ i, ask i → (a = i ↔ b = i)) → a = b) ↔
    ∀ a b : C, ¬ask a → ¬ask b → a = b := by
  constructor
  · intro h a b p q
    exact h a b fun i ai => iff_of_false (fun e => p (e.symm ▸ ai)) (fun e => q (e.symm ▸ ai))
  · intro h a b same
    by_cases p : ask a
    · exact ((same a p).mp rfl).symm
    by_cases q : ask b
    · exact (same b q).mpr rfl
    exact h a b p q

/-! 固定已给假令、确得该脉。I 是带部位的所列证据，每一位置可单独回答。
    全有、全无分别给充分方向，中间不加门槛。 -/
variable {I K : Type}

def Ends (x : I → Prop) (q : Prop) :=
  ((∀ i, x i) → q) ∧ ((∀ i, ¬x i) → ¬q)

theorem attainable (x : I → Prop) [Nonempty I] : ∃ q, Ends x q := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨x i,fun h => h i,fun h => h i⟩

/-- 一份部分记录容许的全部归属。若不在假令得脉域，两个方向均不约束。 -/
theorem complete_iff (e : Evidence I) (gate q : Prop) :
    (∃ x, e.Fits x ∧ (gate → Ends x q)) ↔
    Disjoint e.negative e.positive ∧
    (gate → ((∀ i, e.positive i) → q) ∧ ((∀ i, e.negative i) → ¬q)) := by
  constructor
  · rintro ⟨x,fit,h⟩
    exact ⟨(evidence_possible e).mp ⟨x,fit⟩,fun g =>
      ⟨fun p => (h g).1 (fun i => fit.1 i (p i)),
       fun n => (h g).2 (fun i => fit.2 i (n i))⟩⟩
  · rintro ⟨ok,h⟩
    by_cases t : q
    · exact ⟨fun i => ¬e.negative i,⟨fun i p n => ok i n p,fun _ n k => k n⟩,
        fun g => ⟨fun _ => t, fun n => (h g).2 (fun i => Classical.byContradiction (n i))⟩⟩
    · exact ⟨e.positive,⟨fun _ => id,ok⟩,fun g => ⟨(h g).1,fun _ => t⟩⟩

def Mixed (e : Evidence I) := (∃ i, e.positive i) ∧ (∃ j, e.negative j)

theorem undecided_forever {e : Evidence I} (h : Mixed e) {x : I → Prop} (fit : e.Fits x)
    (q : Prop) : Ends x q := by
  obtain ⟨⟨i,p⟩,⟨j,n⟩⟩ := h
  exact ⟨fun all => (fit.2 j n (all j)).elim,fun none => (none i (fit.1 i p)).elim⟩

/-- 试验另一种释义「不全即非」。一项明否与其余确有者足以区分两读。 -/
theorem stronger_negative (x : I → Prop) (q : Prop) [Nonempty I] :
    (q ↔ ∀ i, x i) ↔ Ends x q ∧ ((∃ i, ¬x i) → ¬q) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  constructor
  · exact fun h => ⟨⟨h.mpr,fun n p => n i (h.mp p i)⟩,fun ⟨j,n⟩ p => n (h.mp p j)⟩
  · exact fun h => ⟨fun p j => Classical.byContradiction fun n => h.2 ⟨j,n⟩ p,h.1.1⟩

/-- 问项只读证据，目标是确定全部允许答案的集合。 -/
def Sufficient (e : Evidence I) (w : I → Prop) :=
  ∀ x y, e.Fits x → e.Fits y → (∀ i, w i → (x i ↔ y i)) → ∀ q, Ends x q ↔ Ends y q

theorem questions_iff (e : Evidence I) (ok : Disjoint e.negative e.positive)
    (w : I → Prop) :
    Possible e.Fits ∧ Sufficient e w ↔ Mixed e ∨ ∀ i, ¬e.positive i → ¬e.negative i → w i := by
  rw [and_iff_right ((evidence_possible e).mpr ok)]
  by_cases m : Mixed e
  · exact iff_of_true (fun _ _ a b _ q =>
      iff_of_true (undecided_forever m a q) (undecided_forever m b q)) (.inl m)
  rw [or_iff_right m]
  let need i := ¬e.positive i ∧ ¬e.negative i
  suffices (∀ x y, e.Fits x → e.Fits y → () = () →
      (∀ i, w i → x i = y i) → Ends x = Ends y) ↔ ∀ i, need i → w i by
    simpa only [Sufficient, need, and_imp, true_implies, funext_iff, eq_iff_iff] using this
  apply Core.least e.Fits (fun _ => ()) Ends (fun i x => x i) need w
  · intro x y a b _ same
    apply congrArg Ends
    funext i
    by_cases p : e.positive i
    · exact propext (iff_of_true (a.1 i p) (b.1 i p))
    by_cases n : e.negative i
    · exact propext (iff_of_false (a.2 i n) (b.2 i n))
    exact same i ⟨p,n⟩
  · classical
    rintro i ⟨u,v⟩
    -- 有肯定时其余全补为见，否则全补为无，第二份记录只翻转第 i 项。
    let p := ∃ j, e.positive j
    let y := fun j => if j = i then ¬p else p
    have a : e.Fits (fun _ => p) := ⟨fun j h => ⟨j,h⟩,fun j n s => m ⟨s,j,n⟩⟩
    have b : e.Fits y := by
      constructor
      · intro j h
        simpa only [y,if_neg (show j ≠ i from fun eq => u (eq ▸ h))] using a.1 j h
      · intro j h
        simpa only [y,if_neg (show j ≠ i from fun eq => v (eq ▸ h))] using a.2 j h
    refine ⟨_,y,a,b,rfl,?_,fun j ne => by simp [y,ne]⟩
    intro eq
    have h : Ends (fun _ : I => p) (y i) := eq.symm ▸ ⟨fun t => t i,fun t => t i⟩
    have no : ¬p := fun t => (show ¬p by simpa [y] using h.1 (fun _ => t)) t
    exact h.2 (fun _ => no) (by simpa [y] using no)

/-! 望闻问切按观察方法分组。来自同一发作、同次和同一病的判断才可接入。
    对应的是实际诊得的同一候，手法、部位及词义的检验由 sameSign 承担。 -/

def addSigns (e : Evidence I) (src : Event → I → Prop) (dst : Event)
    (sameDisease : Event → Prop) (sameSign : Event → I → Prop) : Evidence I :=
  ⟨fun i => e.positive i ∨
    ∃ t, t = dst ∧ sameDisease t ∧ sameSign t i ∧ src t i, e.negative⟩

theorem transfer_exact (e : Evidence I) (src : Event → I → Prop) (dst : Event)
    (sameDisease : Event → Prop) (sameSign : Event → I → Prop)
    (q gate : Prop) :
    let f := addSigns e src dst sameDisease sameSign
    (∃ x, f.Fits x ∧ (gate → Ends x q)) ↔
      Disjoint e.negative e.positive ∧
      (∀ i, e.negative i → sameDisease dst → sameSign dst i → ¬src dst i) ∧
      (gate → (((∀ i, ¬e.positive i → sameDisease dst ∧ sameSign dst i ∧ src dst i) → q) ∧
         ((∀ i, e.negative i) → ¬q))) := by
  dsimp only
  rw [complete_iff]
  simp only [addSigns,Disjoint,exists_eq_left]
  constructor
  · exact fun h => ⟨fun i n p => h.1 i n (.inl p),
      fun i n d s v => h.1 i n (.inr ⟨d,s,v⟩),
      fun g => ⟨fun all => (h.2 g).1 fun i =>
        (Classical.em (e.positive i)).elim Or.inl (fun n => .inr (all i n)),(h.2 g).2⟩⟩
  · exact fun h => ⟨fun i n p => p.elim (h.1 i n) (fun v => h.2.1 i n v.1 v.2.1 v.2.2),
      fun g => ⟨fun all => (h.2.2 g).1 fun i no => (all i).resolve_left no,(h.2.2 g).2⟩⟩

theorem other_visit (e : Evidence I) (src : Event → I → Prop) (dst : Event)
    (sameDisease : Event → Prop) (sameSign : Event → I → Prop)
    (foreignOnly : ∀ t i, src t i → t ≠ dst) :
    addSigns e src dst sameDisease sameSign = e := by
  have none (i) : ¬src dst i := fun h => foreignOnly dst i h rfl
  simp [addSigns,none]

/-! 《灵枢》五脏微小、师传所便和《难经》五十一难。
    在病者的范围内，先分别试设同病「中热消瘅」与「便寒」可向欲寒传递。
    问得的欲见人用一位表示。未问时，另比较留空与要求两侧补全的语义。 -/

theorem pulse_sources :
    Passages.ancestors "消瘅" = Passages.organNames.map (fun o => [o,"小"]) ∧
    ((Passages.five.flatten.filter (fun c => c.result == ("病形","消瘅"))).map (·.focus)) =
      ["微","微","微","微","微"] ∧
    applyTable NJ48.wishes ["欲寒","欲见人"] = ["在腑"] ∧
    applyTable NJ48.wishes ["欲温","不欲见人"] = ["在脏"] ∧
    applyTable NJ48.wishes ["欲寒","不欲见人"] = [] ∧
    applyTable NJ48.wishes ["欲温","欲见人"] = [] :=
  ⟨Passages.fiveWays,by decide⟩

def Inquiry (pulse : I → Prop) (heat compose link cold warm social zang fu : Prop) :=
  ∃ sign : I → Prop, ∃ combined comfortable desire : Prop,
    Included pulse sign ∧
    ((∃ i, sign i) → heat → compose → combined) ∧
    (combined → comfortable) ∧ (link → comfortable → desire) ∧ (cold → desire) ∧
    (desire → social → fu) ∧ (warm → ¬social → zang)

def coldSupport (pulse : I → Prop) (heat compose link cold : Prop) :=
  cold ∨ ((∃ i, pulse i) ∧ heat ∧ compose ∧ link)

/-- 消去三项中间记录和各脏病候。直接问得欲寒保留为独立来源。 -/
theorem inquiry_exact (pulse : I → Prop) (heat compose link cold warm social zang fu : Prop) :
    Inquiry pulse heat compose link cold warm social zang fu ↔
    (coldSupport pulse heat compose link cold → social → fu) ∧
    (warm → ¬social → zang) := by
  constructor
  · rintro ⟨_,_,_,_,sign,comb,c,l,d,f,z⟩
    refine ⟨fun h => f ?_,z⟩
    rcases h with a|⟨⟨i,p⟩,b,k,s⟩
    · exact d a
    · exact l s (c (comb ⟨i,sign i p⟩ b k))
  · rintro ⟨f,z⟩
    let a := (∃ i, pulse i) ∧ heat ∧ compose
    exact ⟨pulse,a,a,coldSupport pulse heat compose link cold,fun _ => id,
      fun p h k => ⟨p,h,k⟩,id,fun l r => .inr ⟨r.1,r.2.1,r.2.2,l⟩,Or.inl,f,z⟩

/-- 未问时要求有一个完整回答。若冷热两种证据并存，仍不能选定一支，
    却可排除两种病位同时为否。没有假定两种病位互斥。 -/
theorem unasked (pulse : I → Prop) (heat compose link cold warm zang fu : Prop) :
    (∃ social, Inquiry pulse heat compose link cold warm social zang fu) ↔
    (coldSupport pulse heat compose link cold → fu) ∨ (warm → zang) := by
  simp only [inquiry_exact]
  constructor
  · rintro ⟨s,f,z⟩
    exact (Classical.em s).elim (fun p => .inl (fun h => f h p)) (fun n => .inr (fun h => z h n))
  · rintro (f|z)
    · exact ⟨True,fun c _ => f c,fun _ t => (t trivial).elim⟩
    · exact ⟨False,fun _ t => t.elim,fun w _ => z w⟩

theorem joint_disjunction (zang fu : Prop) :
    (∃ social, Inquiry (fun _ : Unit => True) True True True False True social zang fu) ↔
    fu ∨ zang := by
  simp [unasked,coldSupport]

/-! 将归属翻转后放在首位。恰好排除两个常量向量。
    每组固定一项共同选择后，各坐标独立取值。此处只讨论逻辑容许的组合。 -/

def Varied (z : I → Prop) := (∃ i, z i) ∧ (∃ i, ¬z i)

theorem encoding {n : Nat} (z : Fin (n+1) → Prop) :
    Ends (fun i : Fin n => z i.succ) (¬z 0) ↔ Varied z := by
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro nowhere
      exact h.2 (fun i a => nowhere ⟨i.succ,a⟩) (fun a => nowhere ⟨0,a⟩)
    · apply Classical.byContradiction
      intro nowhere
      have yes (i) : z i := Classical.byContradiction fun no => nowhere ⟨i,no⟩
      exact h.1 (fun i => yes i.succ) (yes 0)
  · rintro ⟨⟨i,a⟩,⟨j,b⟩⟩
    constructor
    · intro all t
      exact b (Fin.cases t all j)
    · intro none t
      exact (Fin.cases (motive := fun k => ¬z k) t none i) a

theorem missing_coordinate (z : I → Prop) (i j : I) (ne : i ≠ j) :
    ∃ y, Varied y ∧ ∀ k, k ≠ i → (y k ↔ z k) := by
  classical
  refine ⟨fun k => if k = i then ¬z j else z k,?_,fun k h => by simp [h]⟩
  by_cases t : z j
  · exact ⟨⟨j,by simp [Ne.symm ne,t]⟩,⟨i,by simp [t]⟩⟩
  · exact ⟨⟨i,by simp [t]⟩,⟨j,by simp [Ne.symm ne,t]⟩⟩

def Represents (b : K → I → Prop → Prop) :=
  ∀ z, Varied z ↔ ∃ k, ∀ i, b k i (z i)

/-- 每个仅一处肯定的向量必须占用不同的组，否则可拼出全否。 -/
theorem minimum_groups (others : ∀ i : I, ∃ j, j ≠ i)
    (b : K → I → Prop → Prop) (h : Represents b) :
    ∃ f : I → K, Function.Injective f := by
  suffices ∃ f : I → K, Function.Injective f ∧ ∀ i j, b (f i) j (j = i) from
    this.imp fun _ p => p.1
  apply Core.matching (fun i k => ∀ j, b k j (j = i))
    (fun i => (h (fun j => j = i)).mp ⟨⟨i,rfl⟩,others i⟩)
  intro i j k a c
  by_cases same : i = j
  · exact same
  have empty : Varied (fun _ : I => False) := by
    apply (h _).mpr
    refine ⟨k,fun t => ?_⟩
    by_cases e : t = i
    · subst t
      simpa [same] using c i
    · simpa [e] using a t
  exact empty.1.choose_spec.elim

def next {n : Nat} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val < n then ⟨i.val+1, by omega⟩ else 0

def boundary {n : Nat} (k i : Fin (n+1)) (p : Prop) :=
  (i = k → p) ∧ (i = next k → ¬p)

/-- 有真有假时，沿固定的环必遇到真到假的一步。环的方向与证据次序无关。 -/
theorem cycle_exact (n : Nat) : Represents (boundary (n := n)) := by
  intro z
  constructor
  · rintro ⟨⟨i,p⟩,⟨j,q⟩⟩
    apply Classical.byContradiction
    intro bad
    have step (k : Fin (n+1)) (hk : z k) : z (next k) := by
      apply Classical.byContradiction
      exact fun no => bad ⟨k,fun a => ⟨fun e => e.symm ▸ hk,fun e => e.symm ▸ no⟩⟩
    have go (k : Fin n) (hk : z k.castSucc) : z k.succ := by
      have eq : next k.castSucc = k.succ := by simp [next,k.isLt,Fin.succ]
      exact eq ▸ step _ hk
    have last : z (Fin.last n) := by
      induction i using Fin.reverseInduction with
      | last => exact p
      | cast k ih => exact ih (go k p)
    have zero : z 0 := by simpa [next] using step _ last
    exact q (Fin.induction zero go j)
  · rintro ⟨k,h⟩
    exact ⟨⟨k,(h k).1 rfl⟩,⟨next k,(h _).2 rfl⟩⟩

/-! 每个诊法可以带一整组证据。一个诊法读不到其他诊法的记录。
    分组必须事先指定，归属单占一组。 -/
variable {J : Type}

def Grouped (g : I → J) (b : K → J → (I → Prop) → Prop) :=
  (∀ k j x y, (∀ i, g i = j → (x i ↔ y i)) → b k j x → b k j y) ∧
  (∀ z, Varied z ↔ ∃ k, ∀ j, b k j z)

/-- 将组内各项限制成同值，仍有逐组的下界。 -/
theorem grouped_minimum (g : I → J) (onto : Function.Surjective g)
    (others : ∀ j : J, ∃ l, l ≠ j)
    (b : K → J → (I → Prop) → Prop) (h : Grouped g b) :
    ∃ f : J → K, Function.Injective f := by
  apply minimum_groups others (fun k j p => b k j (fun _ => p))
  intro z
  constructor
  · rintro ⟨⟨j,p⟩,⟨l,q⟩⟩
    obtain ⟨i,rfl⟩ := onto j
    obtain ⟨a,rfl⟩ := onto l
    obtain ⟨k,ok⟩ := (h.2 (fun t => z (g t))).mp ⟨⟨i,p⟩,⟨a,q⟩⟩
    exact ⟨k,fun s => h.1 k s _ _ (fun t e => by simp [e]) (ok s)⟩
  · rintro ⟨k,ok⟩
    have fine : Varied (fun i => z (g i)) :=
      (h.2 _).mpr ⟨k,fun s => h.1 k s (fun _ => z s) _ (fun t e => by simp [e]) (ok s)⟩
    obtain ⟨⟨i,p⟩,⟨a,q⟩⟩ := fine
    exact ⟨⟨g i,p⟩,⟨g a,q⟩⟩

def entry {n : Nat} (g : I → Fin (n+1)) (k j : Fin (n+1)) (z : I → Prop) :=
  (j = k → ∃ i, g i = j ∧ z i) ∧ (j = next k → ∃ i, g i = j ∧ ¬z i)

/-- 同组内允许有正有反。只需向相邻两组各取所需符号的一个见证。 -/
theorem grouped_cycle {n : Nat} (g : I → Fin (n+1)) (onto : Function.Surjective g) :
    Grouped g (entry g) := by
  constructor
  · rintro k j x y same ⟨yes,no⟩
    constructor
    · intro e
      obtain ⟨i,p,q⟩ := yes e
      exact ⟨i,p,(same i p).mp q⟩
    · intro e
      obtain ⟨i,p,q⟩ := no e
      exact ⟨i,p,fun t => q ((same i p).mpr t)⟩
  · intro z
    constructor
    · rintro ⟨⟨a,p⟩,⟨d,m⟩⟩
      let hit := fun j => ∃ i, g i = j ∧ z i
      have edge : ∃ k, hit k ∧ ∃ i, g i = next k ∧ ¬z i := by
        by_cases full : ∀ j, hit j
        · have prev : ∀ j : Fin (n+1), ∃ k, next k = j := by
            intro j
            refine Fin.cases ⟨Fin.last n,by simp [next]⟩ (fun i => ?_) j
            exact ⟨i.castSucc,by simp [next,i.isLt,Fin.succ]⟩
          obtain ⟨k,hk⟩ := prev (g d)
          exact ⟨k,full k,d,hk.symm,m⟩
        · have varied : Varied hit := ⟨⟨g a,a,rfl,p⟩,Classical.byContradiction fun none =>
            full (fun j => Classical.byContradiction fun bad => none ⟨j,bad⟩)⟩
          obtain ⟨k,b⟩ := (cycle_exact n hit).mp varied
          obtain ⟨i,t⟩ := onto (next k)
          exact ⟨k,(b k).1 rfl,i,t,fun q => (b _).2 rfl ⟨i,t,q⟩⟩
      obtain ⟨k,h,l⟩ := edge
      exact ⟨k,fun j => ⟨fun e => e.symm ▸ h,fun e => e.symm ▸ l⟩⟩
    · rintro ⟨k,h⟩
      obtain ⟨i,_,p⟩ := (h k).1 rfl
      obtain ⟨j,_,q⟩ := (h _).2 rfl
      exact ⟨⟨i,p⟩,⟨j,q⟩⟩

/-! 《灵枢·论疾诊尺》五种目色指病位。将本处病位当作十六难本次受病归属，
    另需同一疾病与义项对齐。两侧的单独判断在不作此对应时均应保留。 -/

def Eye (e : Evidence I) (gate color same transfer : Prop) :=
  ∃ x located q, e.Fits x ∧ (gate → Ends x q) ∧ (color → located) ∧
    (same → transfer → located → q)

theorem eye_iff (e : Evidence I) [Nonempty I] (gate color same transfer : Prop) :
    Eye e gate color same transfer ↔ Disjoint e.negative e.positive ∧
    ¬(gate ∧ color ∧ same ∧ transfer ∧ ∀ i, e.negative i) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  constructor
  · rintro ⟨x,_,_,fit,h,c,link⟩
    exact ⟨(evidence_possible e).mp ⟨x,fit⟩,fun ⟨g,p,s,t,no⟩ =>
      (h g).2 (fun j => fit.2 j (no j)) (link s t (c p))⟩
  · rintro ⟨ok,clear⟩
    let q := ¬(gate ∧ ∀ j, e.negative j)
    obtain ⟨x,fit,h⟩ := (complete_iff e gate q).mpr
      ⟨ok,fun g => ⟨fun all n => ok i (n.2 i) (all i),fun no a => a ⟨g,no⟩⟩⟩
    exact ⟨x,color,q,fit,h,id,fun s t p n => clear ⟨n.1,p,s,t,n.2⟩⟩

/-- 改读「无是」为不全，目色异议由全部明否扩至至少一项明否。
    仍需实际的否定，缺记不能代替。 -/
theorem strict_eye_iff (e : Evidence I) (gate color same transfer : Prop) :
    (∃ x located q, e.Fits x ∧ (gate → (q ↔ ∀ i, x i)) ∧
      (color → located) ∧ (same → transfer → located → q)) ↔
    Disjoint e.negative e.positive ∧
    ¬(gate ∧ color ∧ same ∧ transfer ∧ ∃ i, e.negative i) := by
  constructor
  · rintro ⟨x,_,_,fit,h,c,link⟩
    exact ⟨(evidence_possible e).mp ⟨x,fit⟩,fun ⟨g,p,s,t,i,n⟩ =>
      fit.2 i n ((h g).mp (link s t (c p)) i)⟩
  · rintro ⟨ok,clear⟩
    exact ⟨fun i => ¬e.negative i,color,(gate → ∀ i, ¬e.negative i),
      ⟨fun i p n => ok i n p,fun _ n k => k n⟩,
      fun g => ⟨fun h => h g,fun h _ => h⟩,id,
      fun s t p g i n => clear ⟨g,p,s,t,i,n⟩⟩

/-- 确认同一组所见时，病位关系可以与归属的两端充分条件合并。
    分类改名、增加隐变量、换表示都无法容纳这组相反要求。 -/
theorem no_joint_representation {U : Type} (x : U → I → Prop) (q located : U → Prop)
    (preserve : ∀ u, Ends (x u) (q u)) (transfer : ∀ u, located u → q u) :
    ¬∃ u, located u ∧ ∀ i, ¬x u i := by
  rintro ⟨u,h,no⟩
  exact (preserve u).2 no (transfer u h)

/-! 青面设例，《素问》所列赤目、黑目，《难经》十三难的相胜相生及
    《灵枢》所引预后。应脉、实见脉、不得应脉分别取证。 -/

def generates (r : String → Prop) :=
  (r "浮" ∧ r "大" ∧ r "散") ∨ (r "小" ∧ r "滑")

abbrev overcomes := MedicalHarness.Global.Books.LS.Pulse.alternatives

theorem simultaneous :
    ∃ r, generates r ∧ overcomes r ∧
      MedicalHarness.Global.Books.LS.Pulse.commentary r ∧ ¬r "弦" ∧ ¬r "急" := by
  refine ⟨fun s => s ∈ (["浮","大","散","缓"] : Terms),?_⟩
  simp [generates,overcomes,Books.LS.Pulse.alternatives,Books.LS.Pulse.commentary]

/-- 若「若」按分支、两种相反预后各自按单向推论，至少一条死候与一条已候
    需要落实到同一互斥结局才冲突。SW、LS 是采纳相应预后的独立开关。
    生支承「不得」时 needMiss 为真，若依十三难旧表分句则为假。 -/
def Forecast (r : String → Prop) (green redOrBlack miss sw ls link needMiss align exclude : Prop) :=
  ∃ win grow dies ends : Prop,
    (green → link → overcomes r → win) ∧ (green → link → generates r → grow) ∧
    (sw → green → redOrBlack → dies) ∧ (ls → miss → win → dies) ∧
    (ls → (needMiss → miss) → grow → ends) ∧ (align → exclude → dies → ¬ends)

theorem forecast_iff (r : String → Prop) (green redOrBlack miss sw ls link needMiss align exclude : Prop) :
    Forecast r green redOrBlack miss sw ls link needMiss align exclude ↔
    ¬(green ∧ ls ∧ link ∧ (needMiss → miss) ∧ generates r ∧ align ∧ exclude ∧
      ((sw ∧ redOrBlack) ∨ (miss ∧ overcomes r))) := by
  constructor
  · rintro ⟨_,_,_,_,w,g,a,b,c,d⟩ ⟨f,l,k,n,p,s,e,h⟩
    exact d s e (h.elim (fun t => a t.1 f t.2) (fun t => b l t.1 (w f k t.2))) (c l n (g f k p))
  · intro ok
    let win := green ∧ link ∧ overcomes r
    let grow := green ∧ link ∧ generates r
    let dies := (sw ∧ green ∧ redOrBlack) ∨ (ls ∧ miss ∧ win)
    let ends := ls ∧ (needMiss → miss) ∧ grow
    refine ⟨win,grow,dies,ends,fun a b c => ⟨a,b,c⟩,fun a b c => ⟨a,b,c⟩,
      fun a b c => .inl ⟨a,b,c⟩,fun a b c => .inr ⟨a,b,c⟩,fun a b c => ⟨a,b,c⟩,?_⟩
    rintro a b h ⟨l,n,f,k,p⟩
    exact ok ⟨f,l,k,n,p,a,b,h.elim (fun t => .inl ⟨t.1,t.2.2⟩) (fun t => .inr ⟨t.2.1,t.2.2.2.2⟩)⟩

theorem different_scopes :
    let r := fun s => s ∈ (["浮","大","散"] : Terms)
    Forecast r True True False True True True True True True ∧
    ¬Forecast r True True False True True True False True True ∧
    ¬Forecast r True True True True True True True True True ∧
    Forecast r True True True True True True True False True ∧
    Forecast r True True True True True False True True True := by
  simp [forecast_iff,generates]

end MedicalHarness.Unified.FourExams
