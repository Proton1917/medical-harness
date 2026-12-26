import MedicalHarness.Global.Books.LS.Original
import MedicalHarness.Global.Semantics.Scope
import MedicalHarness.Global.Semantics.Judgment
import MedicalHarness.Studies.LS66
import MedicalHarness.Studies.X03
import MedicalHarness.Studies.X19
import MedicalHarness.Studies.X18
import MedicalHarness.Studies.X16

/-! 《灵枢》只在相同观察和比较范围内合并。以旧表为输入，不另录经名和常数。 -/
namespace MedicalHarness.Global.Books.LS
open MedicalHarness.Studies

/-- 从三篇记录投影到《五音五味》《九针论》。用同一经名检索两列；
在选定范围内，要求两列由一个函数给出。 -/
def unified (alt : Bool) (keep : String → Prop) :=
  ∃ f : String → String, ∀ r ∈ X19.compare alt, keep r.1 →
    f r.1 = r.2.2.1 ∧ f r.1 = r.2.2.2

def mismatch (alt : Bool) :=
  ((X19.compare alt).filter fun r => r.2.2.1 != r.2.2.2).map Prod.fst

theorem unify_iff (alt : Bool) (keep : String → Prop) :
    unified alt keep ↔ ∀ k ∈ mismatch alt, ¬keep k := by
  constructor
  · rintro ⟨f,h⟩ k hk selected
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
    obtain ⟨mem,ne⟩ := List.mem_filter.mp hr
    obtain ⟨a,b⟩ := h r mem selected
    simp [a.symm.trans b] at ne
  · intro ok
    obtain ⟨_,g,_,tab⟩ := X19.local_consistency alt
    refine ⟨g,fun r hr chosen => ?_⟩
    have eq : r.2.2.1 = r.2.2.2 := by
      apply Classical.byContradiction
      intro diff
      exact ok r.1 (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [diff]⟩,rfl⟩) chosen
    have gval := (tab r hr).2.1
    exact ⟨gval,gval.trans eq⟩

theorem conflicts (alt : Bool) :
    mismatch alt = if alt then ["少阴","厥阴"] else ["厥阴"] := by
  unfold mismatch
  rw [(X19.from_tables alt).2.2.2.2.2]
  cases alt <;> decide

theorem all_selections (alt : Bool) (keep : String → Prop) :
    unified alt keep ↔ ¬keep "厥阴" ∧ (alt = true → ¬keep "少阴") := by
  rw [unify_iff, conflicts]
  cases alt <;> simp [and_comm]

/-- 未把太阴的书间分歧计入书内。逐一撤去冲突的单个同值要求后空集可满足。 -/
theorem scope_difference (alt : Bool) :
    unified alt (· = "太阴") ∧ ¬X19.common (X19.compare alt) (· = "太阴") ∧
    unified alt (fun _ => False) := by
  rw [all_selections,X19.subset_iff,all_selections]
  simp

/-- 《病传》对同一传变过程的一段计算所间脏数。none 表示无据，
0 表示已知依次相传。两次发作不得共用一次观察。 -/
def serial (n : Option Nat) := n = some 0
def skipping (n : Option Nat) := ∃ k, n = some k ∧ 1 ≤ k ∧ k ≤ 4

theorem no_joint_advice (n : Option Nat) : ¬(serial n ∧ skipping n) := by
  rintro ⟨rfl,k,eq,lo,_⟩
  cases eq
  omega

theorem both_reachable :
    serial (some 0) ∧ (∀ k, 1 ≤ k → k ≤ 4 → skipping (some k)) ∧
    ¬serial none ∧ ¬skipping none ∧ ¬skipping (some 5) := by
  refine ⟨rfl,fun k a b => ⟨k,rfl,a,b⟩,by simp [serial],?_,?_⟩
  · rintro ⟨_,eq,_⟩
    cases eq
  · rintro ⟨_,eq,_,hi⟩
    cases eq
    omega

/-- 同一病程同一比较段才要求所间脏数一致。任意对象域上，
两条相反语气若各有其前件见证，两个见证不能同指。 -/
theorem distinct_segments {α : Type} (gap : α → Option Nat) (x y : α)
    (a : serial (gap x)) (b : skipping (gap y)) : x ≠ y := by
  rintro rfl
  exact no_joint_advice _ ⟨a,b⟩

/-- 七条逐段计日表以起处为键；强并末候时，前三次传变相同也不足以统一胃起。 -/
theorem stomach_gap (alt : Bool) :
    ∃ p ∈ X18.matched, p.1.origin = "胃" ∧
      p.1.intervals.sum = LS42.elapsed p.2 + 4 ∧ p.1.summer = X18.summer p.2 alt := by
  refine ⟨X18.matched[5],List.getElem_mem _,?_⟩
  cases alt <;> decide

/-- 《热病》第五禁刺的阴性条件须有明示依据。相同的部分记录
可补成「汗不出」或「汗大出」，同一时点不能同时支持两支。 -/
theorem fifth_open (g : List String) (heat : "热病" ∈ g) (vomit : "呕" ∈ g)
    (blood : "下血" ∈ g) (missing : "汗不出" ∉ g) :
    "不可刺" ∉ WBCore.answers X16.earlier g ∧
    "不可刺" ∈ WBCore.answers X16.earlier ("汗不出" :: g) ∧
    "不可刺" ∈ WBCore.answers X16.original ("汗大出" :: g) := by
  rw [← X16.same_inputs,← X16.same_inputs]
  simp [WBCore.answers_iff, X16.original, X16.corrected,heat,vomit,blood,missing]

/-- 《病本》与 X03 的附加归类只涉及先热后中满治标。
旧 broaden 是证明相容的较宽见证，不能据此把其他先病条款一同转给先热。 -/
def localGuide (a b : String) (i j : Nat) (t : String) :=
  LS25.Rule a b i j t ∨
    (a = "熱" ∧ b = "中滿" ∧ t = "標" ∧ LS25.Rule "病" b i j t)

theorem guide_model : X03.Both X03.explicit localGuide ∧ X03.bridge localGuide := by
  refine ⟨X03.base (fun _ _ _ _ _ h => .inl h),?_⟩
  rintro i j (r | ⟨e,_⟩)
  · exact .inr ⟨rfl,rfl,rfl,r⟩
  · exact ((by decide : "病" ≠ "熱") e).elim

theorem preserve_target (i j : Nat) :
    localGuide "熱" "中滿" i j "標" ↔ LS25.broaden "熱" "中滿" i j "標" := by
  simp [localGuide,LS25.broaden]

theorem unchanged {a b t : String} {i j : Nat}
    (other : ¬(a = "熱" ∧ b = "中滿" ∧ t = "標")) :
    localGuide a b i j t ↔ LS25.Rule a b i j t :=
  ⟨fun h => h.elim id (fun k => (other ⟨k.1,k.2.1,k.2.2.1⟩).elim),Or.inl⟩

theorem extra_branches (b : String) (h : b ∈ ["逆","寒","泄"]) :
    LS25.broaden "熱" b 1 2 "本" ∧ ¬localGuide "熱" b 1 2 "本" := by
  rw [unchanged (by simp)]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> unfold LS25.broaden <;> decide

/-- 已给定热与中满两次事件时，不能把别次发作的中满借来。 -/
theorem paired_iff (time : Event → Nat) (x y : Event) :
    (x.episode = y.episode ∧ X03.explicit "熱" "中滿" (time x) (time y) "標" ∧
     localGuide "熱" "中滿" (time x) (time y) "標") ↔ x.Before time y := by
  rw [preserve_target,X03.order_exact]
  rfl

/-- 同一发作的先后次序不由两次记录的存在决定。 -/
theorem unknown_pair (x y : Event) (same : x.episode = y.episode) (diff : x ≠ y) :
    Underdetermined (fun _ : Event → Nat => True) (fun t => x.Before t y) := by
  refine ⟨⟨fun e => if e = x then 0 else 1,trivial,same,?_⟩,
          ⟨fun e => if e = y then 0 else 1,trivial,?_⟩⟩
  · simp [Ne.symm diff]
  · simp [Event.Before,diff]

/-- 在同一规范范围比较《病传》依次与间传的针刺意见和《热病》第五禁刺。
热病、汗不出、呕、下血均须明示；若同次间传亦满足第五禁刺，
在许可与禁令互斥的附加解释下才造成新的冲突。 -/
def needleClaims (n : Option Nat) (ban : Prop) (m : Modal Unit) :=
  match m.aspect with
  | .forbidden => serial n ∨ ban
  | .permitted => skipping n
  | _ => False

theorem needle_iff (n : Option Nat) (ban : Prop) :
    Possible (Respects (needleClaims n ban) (fun _ => False)) ↔ ¬(skipping n ∧ ban) := by
  rw [ground_iff]
  constructor
  · rintro ⟨norm,_⟩ ⟨skip,ban⟩
    exact (norm () (Or.inr ban)).2 skip
  · intro h
    refine ⟨fun _ ban => ⟨id,fun skip => ?_⟩,fun _ _ => id⟩
    exact Or.elim ban (fun seq => no_joint_advice n ⟨seq,skip⟩) (fun b => h ⟨skip,b⟩)

theorem joint_needle_iff (n : Option Nat) (g : List String) :
    Possible (Respects (needleClaims n ("不可刺" ∈ WBCore.answers X16.earlier g))
      (fun _ => False)) ↔
    ¬(skipping n ∧ "热病" ∈ g ∧ "汗不出" ∈ g ∧ "呕" ∈ g ∧ "下血" ∈ g) := by
  rw [needle_iff, ← X16.exact_condition, X16.same_inputs]

/-- 九项不可刺沿用旧表的十支（第七项二选一）。勿刺肤等另有对象或措辞，
不按字面合并。整表触发的充要条件使任何超集冲突都可追到具体分支。 -/
def nineBan (g : List String) := ("禁令","不可刺") ∈ LSMore.answers LSMore.feverBans g

theorem all_bans (n : Option Nat) (g : List String) :
    Possible (Respects (needleClaims n (nineBan g)) (fun _ => False)) ↔
    ¬(skipping n ∧ ∃ r ∈ LSMore.feverBans, r.result = ("禁令","不可刺") ∧ r.full ⊆ g) := by
  rw [needle_iff]
  have eq : nineBan g ↔ ∃ r ∈ LSMore.feverBans, r.result = ("禁令","不可刺") ∧ r.full ⊆ g := by
    simp only [nineBan,LSMore.answers,Evidence.derive,List.mem_map,List.mem_filter,Evidence.applies_iff]
    constructor
    · rintro ⟨r,⟨mem,ap⟩,res⟩
      obtain ⟨c,hc,rfl⟩ := mem
      exact ⟨c,hc,res,fun {_} h => ap _ h⟩
    · rintro ⟨r,hr,res,ap⟩
      exact ⟨r.rule,⟨⟨r,hr,rfl⟩, fun _ h => ap h⟩,res⟩
  rw [eq]

def guards := (LSMore.feverBans.filter (fun r => r.result == ("禁令","不可刺"))).map
  LSMore.Case.full

set_option maxHeartbeats 1400000 in
theorem incomparable : guards.length = 10 ∧ guards.Nodup ∧
    (guards.all fun g => !g.isEmpty && g.all fun x =>
      !guards.any fun h => decide (h ⊆ g.erase x)) = true := by decide

/-- 《骨度》上节及上七节。用七十分之一分为一格，故一厘七格。
杨注每节余七分之二分，马注每节余一厘。总长三尺固定，余量只约束下段合长。 -/
def upper (yang : Bool) := 14*70 + if yang then 20 else 7
def seven (yang : Bool) := if yang then 100*70 else 98*70 + 49
def spine (yang : Bool) (one top rest : Nat) :=
  one = upper yang ∧ top = seven yang ∧ 7*one = top ∧ top + rest = 300*70

theorem spine_models (yang : Bool) :
    ∃ one top rest, spine yang one top rest ∧ 0 < one ∧ 0 < rest := by
  refine ⟨upper yang,seven yang,300*70-seven yang,?_⟩
  cases yang <;> unfold spine <;> decide

theorem no_mix (a b : Bool) : 7 * upper a = seven b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem uniform_segments (yang : Bool) {one top rest : Nat} (h : spine yang one top rest) :
    14*one = rest ↔ yang = true := by
  unfold spine upper seven at h
  cases yang <;> simp at * <;> omega

/-- 百病始生六次传舍及留着成积。同一病程中的每次留着均要另给证据。
在所有符合该表的模型中，皮肤起病必传到第 n 站，恰需此前逐站留着。 -/
def retained (stays : Nat → Prop) (n : Nat) := ∀ i, i < n → stays i

theorem least_spread (stays : Nat → Prop) :
    retained stays 0 ∧ LS66.Spread (retained stays) stays := by
  refine ⟨fun i h => False.elim (by omega),?_⟩
  intro i _ prior next k hk
  by_cases equal : k = i
  · exact equal.symm ▸ next
  · exact prior k (by omega)

theorem path_exact (stays : Nat → Prop) (n : Nat) (hn : n < LS66.path.length) :
    Forced (fun p => p 0 ∧ LS66.Spread p stays) (fun p => p n) ↔ retained stays n := by
  have fit := least_spread stays
  exact ⟨fun h => h.2 _ fit, fun h =>
    ⟨⟨_,fit⟩,fun _ witness => LS66.propagate witness.2 witness.1 hn h⟩⟩

theorem missing_stage (stays : Nat → Prop) {i n : Nat} (earlier : i < n)
    (absent : ¬stays i) :
    Underdetermined (fun p => p 0 ∧ LS66.Spread p stays) (fun p => p n) := by
  refine ⟨⟨fun _ => True,⟨trivial,fun _ _ _ _ => trivial⟩,trivial⟩,
    ⟨_,least_spread stays,fun h => absent (h i earlier)⟩⟩

/-- 不能拿另一病程的留着证据补本程的缺项。 -/
theorem mixed_cases (a b : Episode) (diff : a ≠ b) (k : Nat) :
    ∃ present stays : Episode → Nat → Prop,
      (∀ e, present e 0 ∧ LS66.Spread (present e) (stays e)) ∧
      (∀ j, j < k → stays a j) ∧ stays b k ∧ ¬present a (k+1) := by
  let stays : Episode → Nat → Prop := fun e j => e ≠ a ∨ j ≠ k
  exact ⟨fun e => retained (stays e),stays,fun _ => least_spread _,
    fun _ h => .inr (Nat.ne_of_lt h),.inl (Ne.symm diff),
    fun h => (h k (Nat.lt_succ_self _)).elim (· rfl) (· rfl)⟩

end MedicalHarness.Global.Books.LS
