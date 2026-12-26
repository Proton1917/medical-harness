import MedicalHarness.Global.Replay

/-! 有向理论的可执行覆盖检查。一个开关控制完整的分支表。
    每个外给观察也用一个开关表示，其唯一规则的前件为空。
    多个开关可发出同一条律。只要有一个仍开着，这条律就必须满足。 -/
namespace MedicalHarness.Global.Solver.Provenance
open MedicalHarness.Global.Joint

abbrev Bag := List Int
abbrev Family := List Bag

structure Menu where
  rows : Std.HashMap Int (List (Law Int))
  incompatible : Int → Int → Bool
  testPrefix : Int → Bool

def Menu.laws (d : Menu) (k : Int) := d.rows.getD k []

def Allowed (d : Menu) (on : Int → Prop) :=
  (∀ k, on k → k ∈ d.rows) ∧ ∀ a b, on a → on b → d.incompatible a b = false

def Valid (d : Menu) (on m : Int → Prop) :=
  Replay.consistent m ∧ ∀ k, on k → ∀ r ∈ d.laws k, obey m r

def Bad (d : Menu) (on : Int → Prop) := ¬∃ m, Valid d on m

theorem remains (d : Menu) (on m : Int → Prop) (h : Valid d on m)
    (k : Int) (retain : on k) (r : Law Int) (supported : r ∈ d.laws k) : obey m r :=
  h.2 k retain r supported

/-- 由剩余引文重建选中组。若还保留同组的另一处依据，所选规则完全不变。 -/
def retained {S : Type} (group : S → Int) (source : S → Prop) (k : Int) :=
  ∃ s, source s ∧ group s = k

theorem redundant_citation {S : Type} (group : S → Int) (source : S → Prop) (x y : S)
    (other : source y) (distinct : y ≠ x) (same : group y = group x) :
    retained group (fun s => source s ∧ s ≠ x) = retained group source := by
  funext k
  apply propext
  constructor
  · rintro ⟨s,⟨hs,_⟩,e⟩
    exact ⟨s,hs,e⟩
  · rintro ⟨s,hs,e⟩
    by_cases h : s = x
    · exact ⟨y,⟨other,distinct⟩,same.trans (h ▸ e)⟩
    · exact ⟨s,⟨hs,h⟩,e⟩

/-- 将给定输入编码成零前件律后，整组满足关系恰好回到原表的有向约束和正反一致性。 -/
theorem grouped_iff (d : Menu) (on m given : Int → Prop) (rules : Law Int → Prop)
    (exactly : ∀ r, (∃ k, on k ∧ r ∈ d.laws k) ↔
      rules r ∨ ∃ x, given x ∧ r = ⟨[], some x⟩) :
    Valid d on m ↔ Replay.consistent m ∧ fits rules given m := by
  constructor
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · intro x hx
      obtain ⟨k,hk,hr⟩ := (exactly _).mpr (Or.inr ⟨x,hx,rfl⟩)
      simpa [obey,contains] using h.2 k hk _ hr
    · intro r hr
      obtain ⟨k,hk,hk'⟩ := (exactly r).mpr (Or.inl hr)
      exact h.2 k hk _ hk'
  · rintro ⟨hm,hg,hr⟩
    refine ⟨hm,?_⟩
    intro k hk r h
    rcases (exactly r).mp ⟨k,hk,h⟩ with q | ⟨x,hx,rfl⟩
    · exact hr r q
    · exact fun _ => ⟨x,rfl,hg _ hx⟩

theorem monotone (d : Menu) (a b : Int → Prop) (sub : Within a b) : Bad d a → Bad d b :=
  fun bad ⟨m,h⟩ => bad ⟨m,h.1,fun k hk => h.2 k (sub k hk)⟩

def compatible (d : Menu) (ks : Bag) :=
  ks.all fun a => ks.all fun b => !d.incompatible a b

theorem compatible_of_allowed {d : Menu} {on : Int → Prop} {ks : Bag}
    (good : Allowed d on) (sub : contains on ks) : compatible d ks := by
  simp only [compatible, List.all_eq_true, Bool.not_eq_true']
  exact fun a ha b hb => good.2 a b (sub a ha) (sub b hb)

def witness (d : Menu) (ks m : Bag) : Bool :=
  (m.all fun a => !m.contains (-a)) &&
  ks.all fun k => (d.laws k).all fun r => !(r.needs.all m.contains) || r.gives.any m.contains

theorem witness_sound (d : Menu) (ks m : Bag) (ok : witness d ks m) :
    Valid d (· ∈ ks) (· ∈ m) := by
  rw [witness, Bool.and_eq_true] at ok
  constructor
  · intro a ha hn
    simpa [hn] using List.all_eq_true.mp ok.1 a ha
  · intro k hk r hr ready
    have got := List.all_eq_true.mp (List.all_eq_true.mp ok.2 k hk) r hr
    have body : r.needs.all m.contains := List.all_eq_true.mpr fun a ha =>
      List.contains_iff_mem.mpr (ready a ha)
    cases e : r.gives <;> simp [e,body,Option.any] at got ⊢
    exact got

structure Core where
  keys : Bag
  steps : List Nat
  deletions : List Bag

def validateDeletions (d : Menu) (ks : Bag) : Bag → List Bag → Bool
  | [], [] => true
  | k :: rest, m :: ms =>
      witness d (ks.filter (· != k)) m && validateDeletions d ks rest ms
  | _, _ => false

theorem deletions_sound (d : Menu) (ks keys : Bag) (ms : List Bag)
    (ok : validateDeletions d ks keys ms) (k : Int) (hk : k ∈ keys) :
    ¬Bad d (fun a => a ∈ ks ∧ a ≠ k) := by
  induction keys generalizing ms with
  | nil => contradiction
  | cons j rest ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      rw [validateDeletions, Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hk with rfl | h
      · intro bad
        apply bad
        exact ⟨(· ∈ m),by simpa using witness_sound d _ _ ok.1⟩
      · exact ih ms ok.2 h

def checkCore (d : Menu) (c : Core) : Bool :=
  c.keys.all d.rows.contains && compatible d c.keys &&
  Replay.trace (c.keys.flatMap d.laws).toArray [] c.steps &&
  validateDeletions d c.keys c.keys c.deletions

theorem core_sound (d : Menu) (c : Core) (ok : checkCore d c) :
    Allowed d (· ∈ c.keys) ∧ MinimalBad (Bad d) (· ∈ c.keys) := by
  simp only [checkCore, Bool.and_eq_true] at ok
  refine ⟨⟨?_,?_⟩,?_,deletions_sound d _ _ _ ok.2⟩
  · intro k hk
    exact List.all_eq_true.mp ok.1.1.1 k hk
  · intro a b ha hb
    simpa using (List.all_eq_true.mp (List.all_eq_true.mp ok.1.1.2 a ha) b hb)
  · rintro ⟨m,h⟩
    apply Replay.trace_sound _ m h.1 _ [] c.steps (by simp [contains]) ok.1.2
    intro r hr
    obtain ⟨k,hk,hr⟩ := List.mem_flatMap.mp (List.mem_toArray.mp hr)
    exact h.2 k hk r hr

/-- 一个分叉的左侧共享一组条件，右侧保留其余选择。列的语义按所有叶子还原。 -/
inductive Choices where
  | leaf (rows : Family)
  | fork (common : Bag) (left right : Choices)

def Choices.rows : Choices → Family
  | .leaf gs => gs
  | .fork common left right => (left.rows.map (common ++ ·)) ++ right.rows

def Choices.found (given : Bag) : Choices → Bool
  | .leaf gs => gs.any (fun g => g.all given.contains)
  | .fork common left right =>
    (common.all given.contains && left.found given) || right.found given

theorem Choices.found_sound (t : Choices) (given : Bag) (on : Int → Prop)
    (sub : contains on given) (ok : t.found given) : ∃ g ∈ t.rows, contains on g := by
  have inside : ∀ g : Bag, g.all given.contains → contains on g :=
    fun _ h a ha => sub a (List.contains_iff_mem.mp (List.all_eq_true.mp h a ha))
  induction t with
  | leaf gs =>
    obtain ⟨g,hg,h⟩ := List.any_eq_true.mp ok
    exact ⟨g,hg,inside g h⟩
  | fork common left right ihl ihr =>
    simp only [found, Bool.or_eq_true, Bool.and_eq_true] at ok
    rw [rows]
    rcases ok with ⟨pre,h⟩ | h
    · obtain ⟨g,hg,ok⟩ := ihl h
      exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨g,hg,rfl⟩),
        (Binding.split_needs on common g).mpr ⟨inside common pre,ok⟩⟩
    · obtain ⟨g,hg,ok⟩ := ihr h
      exact ⟨g,List.mem_append_right _ hg,ok⟩

/-- 每个分叉按一个开关把候选反证分成两组。索引不能代替对完整反证的核验。 -/
inductive Cuts where
  | leaf (ids : List Nat)
  | fork (need : Int) (yes no : Cuts)

def Cuts.matches (labels : Bag) (test : Nat → Bool) : Cuts → Bool
  | .leaf ids => ids.any test
  | .fork k yes no => (labels.contains k && yes.matches labels test) || no.matches labels test

theorem Cuts.matches_sound (c : Cuts) (labels : Bag) (test : Nat → Bool)
    (ok : c.matches labels test) : ∃ i, test i := by
  induction c with
  | leaf ids =>
    obtain ⟨i,_,h⟩ := List.any_eq_true.mp ok
    exact ⟨i,h⟩
  | fork k yes no left right =>
    simp only [Cuts.matches, Bool.or_eq_true, Bool.and_eq_true] at ok
    exact ok.elim (fun h => left h.2) right

/-- cuts 仅加速子集搜索。命中仍需回查整组条件。 -/
structure Evidence where
  upper : Std.HashMap Int Choices
  cores : Array Core
  cuts : Std.HashMap Int Cuts

def Evidence.choices (e : Evidence) (a : Int) := e.upper.getD a (.leaf [])
def Evidence.column (e : Evidence) (a : Int) := (e.choices a).rows

def bounded (e : Evidence) (on : Int → Prop) (a : Int) :=
  ∃ ks ∈ e.column a, contains on ks

def listed (e : Evidence) (on : Int → Prop) :=
  ∃ c ∈ e.cores, on = (· ∈ c.keys)

def hit (e : Evidence) (labels : Bag) :=
  labels.any fun k => (e.cuts.getD k (.leaf [])).matches labels fun i =>
    (e.cores[i]?).any fun c => c.keys.all labels.contains

theorem hit_sound (e : Evidence) (on : Int → Prop) (labels : Bag)
    (sub : contains on labels) (found : hit e labels) : Covered (listed e) on := by
  obtain ⟨k,_,h⟩ := List.any_eq_true.mp found
  obtain ⟨i,hx⟩ := Cuts.matches_sound _ _ _ h
  cases eq : e.cores[i]? with
  | none => simp [eq,Option.any] at hx
  | some c =>
    simp only [eq,Option.any] at hx
    refine ⟨(· ∈ c.keys), ⟨c,Array.mem_of_getElem? eq,rfl⟩,?_⟩
    exact fun a ha => sub a (List.contains_iff_mem.mp (List.all_eq_true.mp hx a ha))

def joins (e : Evidence) : Bag → Family
  | [] => [[]]
  | x :: rest => (e.column x).flatMap fun g => (joins e rest).map (g ++ ·)

theorem joins_complete (e : Evidence) (on : Int → Prop) (body : Bag)
    (ready : contains (bounded e on) body) :
    ∃ labels ∈ joins e body, contains on labels := by
  induction body with
  | nil => exact ⟨[],by simp [joins],by simp [contains]⟩
  | cons x xs ih =>
    obtain ⟨g,hg,cover⟩ := ready x (by simp)
    obtain ⟨gs,hgs,ok⟩ := ih fun a ha => ready a (by simp [ha])
    exact ⟨g ++ gs,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨gs,hgs,rfl⟩⟩,
      (Binding.split_needs on g gs).mpr ⟨cover,ok⟩⟩

def implied (d : Menu) (e : Evidence) (labels : Bag) (h : Option Int) :=
  !compatible d (labels.filter d.testPrefix) || match h with
    | none => hit e labels
    | some a => (e.choices a).found labels

theorem implied_sound (d : Menu) (e : Evidence) (on : Int → Prop) (allowed : Allowed d on)
    (absent : ¬Covered (listed e) on) (labels : Bag) (h : Option Int)
    (sub : contains on labels) (ok : implied d e labels h) :
    ∃ a, h = some a ∧ bounded e on a := by
  -- 对合法输入，前缀的任何子集都不会被判为互斥。拒绝前缀只需一对真实冲突。
  have good := compatible_of_allowed (ks := labels.filter d.testPrefix) allowed
    (fun a ha => sub a (List.mem_filter.mp ha).1)
  cases h with
  | none =>
    exact False.elim (absent (hit_sound e on labels sub (by simpa [implied,good] using ok)))
  | some a =>
    simp only [implied,good,Bool.not_true,Bool.false_or] at ok
    exact ⟨a,rfl,Choices.found_sound _ labels on sub ok⟩

/-- 同一前缀下，较大支持集合若已包含较小支持集合，只需保留后者。 -/
def minimalSupports : Family → Family
  | [] => []
  | g::gs =>
    let rest := minimalSupports gs
    if rest.any (fun t => t.all g.contains) then rest
    else g :: rest.filter (fun t => !g.all t.contains)

theorem minimal_supports_sound (on : Int → Prop) (gs : Family)
    (supported : ∃ g ∈ gs, contains on g) :
    ∃ h ∈ minimalSupports gs, contains on h := by
  induction gs with
  | nil => simp at supported
  | cons g gs ih =>
    have restrict : ∀ a b : Bag, contains on a → b.all a.contains → contains on b :=
      fun a b h sub k hk => h k (List.contains_iff_mem.mp (List.all_eq_true.mp sub k hk))
    rw [minimalSupports]
    by_cases here : contains on g
    · split
      · rename_i yes
        obtain ⟨t,ht,ok⟩ := List.any_eq_true.mp yes
        exact ⟨t,ht,restrict g t here ok⟩
      · exact ⟨g,by simp,here⟩
    · obtain ⟨h,member,ok⟩ := supported
      obtain ⟨k,hk,yes⟩ := ih ⟨h,(List.mem_cons.mp member).resolve_left
        (fun eq => here (eq ▸ ok)),ok⟩
      split
      · exact ⟨k,hk,yes⟩
      · have notSub : ¬g.all k.contains := fun sub => here (restrict k g yes sub)
        exact ⟨k,List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hk,by simpa using notSub⟩)),yes⟩

/-- 前缀已满足某项时无需再加标签。超长列逐项递归，避免在末项做平方次相互比较。 -/
def remaining (gs : Family) (prior : Bag) :=
  if gs.any (fun g => g.all prior.contains) then [[]] else
  if gs.length < 4 || gs.length > 512 then gs else
    minimalSupports (gs.map fun g => g.filter (fun a => !prior.contains a))

theorem remaining_sound (on : Int → Prop) (gs : Family) (prior : Bag)
    (supported : ∃ g ∈ gs, contains on g) :
    ∃ h ∈ remaining gs prior, contains on h := by
  rw [remaining]
  split
  · exact ⟨[],by simp,by simp [contains]⟩
  · split
    · exact supported
    · apply minimal_supports_sound
      obtain ⟨g,hg,h⟩ := supported
      exact ⟨_,List.mem_map.mpr ⟨g,hg,rfl⟩,fun x hx => h x (List.mem_filter.mp hx).1⟩

/-- 如果某个子树已有一支全部给定，这棵子树就无需再要求其他开关。
    此处只约去上界的重复要求，原反证和逐删见证保持原顺序。 -/
def Choices.pending (prior : Bag) : Choices → Family
  | .leaf gs => remaining gs prior
  | .fork common left right =>
    if left.found prior && common.all prior.contains || right.found prior then [[]]
    else ((left.pending prior).map (common ++ ·)) ++ right.pending prior

theorem Choices.pending_sound (t : Choices) (on : Int → Prop) (prior : Bag)
    (ok : ∃ g ∈ t.rows, contains on g) : ∃ g ∈ t.pending prior, contains on g := by
  induction t with
  | leaf gs => exact remaining_sound on gs prior ok
  | fork common left right ihl ihr =>
    rw [pending]
    split
    · exact ⟨[],by simp,by simp [contains]⟩
    · obtain ⟨g,hg,h⟩ := ok
      rw [rows,List.mem_append] at hg
      rcases hg with hl | hr
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
        obtain ⟨pre,ready⟩ := (Binding.split_needs on common a).mp h
        obtain ⟨b,hb,yes⟩ := ihl ⟨a,ha,ready⟩
        exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨b,hb,rfl⟩),
          (Binding.split_needs on common b).mpr ⟨pre,yes⟩⟩
      · obtain ⟨b,hb,yes⟩ := ihr ⟨g,hr,h⟩
        exact ⟨b,List.mem_append_right _ hb,yes⟩

/-- 每次只走一个前件的支持列。若前缀已矛盾或已经支持所需目标，则其后缀不必再展开。 -/
def sweep (d : Menu) (e : Evidence) (h : Option Int) (prior : Bag) : Bag → Bool
  | [] => implied d e prior h
  | x::xs => implied d e prior h ||
      ((e.choices x).pending prior).all fun g => sweep d e h (g ++ prior) xs

theorem sweep_sound (d : Menu) (e : Evidence) (on : Int → Prop) (allowed : Allowed d on)
    (absent : ¬Covered (listed e) on) (h : Option Int) (prior body : Bag)
    (sub : contains on prior) (ready : contains (bounded e on) body)
    (ok : sweep d e h prior body) :
    ∃ a, h = some a ∧ bounded e on a := by
  induction body generalizing prior with
  | nil => exact implied_sound d e on allowed absent prior h sub ok
  | cons x xs ih =>
    rw [sweep,Bool.or_eq_true] at ok
    rcases ok with done | step
    · exact implied_sound d e on allowed absent prior h sub done
    · obtain ⟨g,hg,yes⟩ := Choices.pending_sound (e.choices x) on prior (ready x (by simp))
      exact ih (g ++ prior) ((Binding.split_needs _ _ _).mpr ⟨yes,sub⟩)
        (fun z hz => ready z (by simp [hz])) (List.all_eq_true.mp step g hg)

def saturated (d : Menu) (e : Evidence) :=
  (d.rows.keys.all fun k => (d.laws k).all fun r => sweep d e r.gives [k] r.needs) &&
  (e.upper.keys.all fun x => sweep d e none [] [x,-x])

theorem saturation_sound (d : Menu) (e : Evidence) (ok : saturated d e) (on : Int → Prop)
    (allowed : Allowed d on) (absent : ¬Covered (listed e) on) : Valid d on (bounded e on) := by
  rw [saturated, Bool.and_eq_true] at ok
  constructor
  · intro x hx hn
    have key : x ∈ e.upper := by
      apply Classical.byContradiction
      intro h
      obtain ⟨ks,hk,_⟩ := hx
      simp [Evidence.column,Evidence.choices,Choices.rows,Std.HashMap.getD_eq_fallback h] at hk
    have valid := List.all_eq_true.mp ok.2 x (Std.HashMap.mem_keys.mpr key)
    obtain ⟨_,bad,_⟩ := sweep_sound d e on allowed absent none [] [x,-x]
      (by simp [contains]) (by simp [contains,hx,hn]) valid
    contradiction
  · intro k hk r hr ready
    have rules := List.all_eq_true.mp ok.1 k (Std.HashMap.mem_keys.mpr (allowed.1 k hk))
    exact sweep_sound d e on allowed absent r.gives [k] r.needs
      (by simpa [contains] using hk) ready (List.all_eq_true.mp rules r hr)

def validate (d : Menu) (e : Evidence) :=
  e.cores.toList.all (checkCore d) && saturated d e

/-- 各组读入时已用原始见证通过 checkCore。其后只需保存按原序号索引的开关，
    完整性检查和冲突判定均不再依赖逐删赋值。 -/
theorem streamed_cover (d : Menu) (e : Evidence)
    (checked : ∀ c ∈ e.cores, ∃ original, original.keys = c.keys ∧ checkCore d original)
    (closed : saturated d e) (on : Int → Prop) (allowed : Allowed d on) :
    (Bad d on ↔ Covered (listed e) on) ∧ (MinimalBad (Bad d) on ↔ listed e on) := by
  refine Joint.cover_exact (monotone d) (Allowed d) (listed e) ?_ ?_ on allowed
  · rintro _ ⟨c,h,rfl⟩
    obtain ⟨original,eq,ok⟩ := checked c h
    rw [← eq]
    exact (core_sound d original ok).2
  · intro x hx bad
    exact Classical.byContradiction fun missing =>
      bad ⟨_, saturation_sound d e closed x hx missing⟩

theorem exact_cover (d : Menu) (e : Evidence) (ok : validate d e) (on : Int → Prop)
    (allowed : Allowed d on) :
    (Bad d on ↔ Covered (listed e) on) ∧ (MinimalBad (Bad d) on ↔ listed e on) := by
  rw [validate,Bool.and_eq_true] at ok
  exact streamed_cover d e (fun c h =>
    ⟨c,rfl,List.all_eq_true.mp ok.1 c (by simpa using h)⟩) ok.2 on allowed

/-- 固定全部规则后，只要输入包含某个冲突组的观察部分，便无法补全。 -/
theorem fixed_rules (d : Menu) (e : Evidence) (ok : validate d e) (fixed inputs : Int → Prop)
    (allowed : Allowed d (fun k => fixed k ∨ inputs k)) :
    Bad d (fun k => fixed k ∨ inputs k) ↔
      ∃ c ∈ e.cores, ∀ k ∈ c.keys, ¬fixed k → inputs k := by
  rw [(exact_cover d e ok _ allowed).1]
  constructor
  · rintro ⟨_,⟨c,hc,rfl⟩,sub⟩
    exact ⟨c,hc,fun k hk n => (sub k hk).resolve_left n⟩
  · rintro ⟨c,hc,h⟩
    refine ⟨_,⟨c,hc,rfl⟩,?_⟩
    intro k hk
    by_cases q : fixed k
    · exact Or.inl q
    · exact Or.inr (h k hk q)

/-- 同时命中的每个冲突都必须失去至少一个外给前件。规则组本身不撤销。 -/
def repairs (e : Evidence) (fixed given drop : Int → Prop) :=
  ∀ c ∈ e.cores, (∀ k ∈ c.keys, ¬fixed k → given k) →
    ∃ k ∈ c.keys, ¬fixed k ∧ drop k

theorem restored_iff (d : Menu) (e : Evidence) (ok : validate d e)
    (fixed given drop : Int → Prop) (allowed : Allowed d (fun k => fixed k ∨ given k)) :
    (∃ m, Valid d (fun k => fixed k ∨ (given k ∧ ¬drop k)) m) ↔ repairs e fixed given drop := by
  have sub : ∀ k, fixed k ∨ (given k ∧ ¬drop k) → fixed k ∨ given k :=
    fun _ h => h.imp_right And.left
  have good : Allowed d (fun k => fixed k ∨ (given k ∧ ¬drop k)) :=
    ⟨fun k h => allowed.1 k (sub k h), fun a b ha hb => allowed.2 a b (sub a ha) (sub b hb)⟩
  have eq := fixed_rules d e ok fixed (fun k => given k ∧ ¬drop k) good
  constructor
  · intro model c hc before
    apply Classical.byContradiction
    intro missed
    exact eq.mpr ⟨c,hc,fun k hk free =>
      ⟨before k hk free,fun removed => missed ⟨k,hk,free,removed⟩⟩⟩ model
  · intro repair
    apply Classical.byContradiction
    intro bad
    obtain ⟨c,hc,after⟩ := eq.mp bad
    obtain ⟨k,hk,varied,removed⟩ := repair c hc fun k hk v => (after k hk v).1
    exact (after k hk varied).2 removed

/-- 在已恢复相容的撤项中，某一项不可省，恰当且仅当它单独挡住了某个原冲突。 -/
theorem indispensable_iff (e : Evidence) (fixed given drop : Int → Prop)
    (sufficient : repairs e fixed given drop) (k : Int) :
    ¬repairs e fixed given (fun x => drop x ∧ x ≠ k) ↔
    ∃ c ∈ e.cores, (∀ x ∈ c.keys, ¬fixed x → given x) ∧
      ((k ∈ c.keys ∧ ¬fixed k ∧ drop k) ∧
       ∀ x ∈ c.keys, ¬fixed x → drop x → x = k) := by
  constructor
  · intro needed
    apply Classical.byContradiction
    intro missing
    apply needed
    intro c hc before
    apply Classical.byContradiction
    intro lost
    obtain ⟨a,ha,free,gone⟩ := sufficient c hc before
    have only : ∀ x ∈ c.keys, ¬fixed x → drop x → x = k := by
      intro x hx localInput removed
      exact Classical.byContradiction fun neq => lost ⟨x,hx,localInput,removed,neq⟩
    have eq := only a ha free gone
    exact missing ⟨c,hc,before,eq ▸ And.intro ha (And.intro free gone),only⟩
  · rintro ⟨c,hc,before,_,only⟩ alternative
    obtain ⟨x,hx,notFixed,removed,neq⟩ := alternative c hc before
    exact neq (only x hx notFixed removed)

end MedicalHarness.Global.Solver.Provenance
