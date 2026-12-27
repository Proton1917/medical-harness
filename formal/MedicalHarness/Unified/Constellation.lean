import MedicalHarness.Global.Interpretation.LabelClosure
import MedicalHarness.Unified.Irredundance

/-! 分书数按一份输入上真正需要合用的规则计。一个原式可有几处独立来源，
    也可要求一组引文齐备。这里只规定来源开关，原式和有号观察沿用原表。 -/
namespace MedicalHarness.Unified.Constellation
open Global Global.Joint
open Global.Interpretation.LabelClosure (Bad joined)

variable {I A : Type}

abbrev Part (I : Type) := I → Prop

/-- 外层析取容许同一律有几组充分出处。内层合取要求选中本组的全部出处。
    空组给公共规则；没有任何组则不能启用。 -/
def enabled (origin : Law A → Part I → Prop) (books : Part I) (r : Law A) :=
  Covered (origin r) books

theorem source_mono {origin : Law A → Part I → Prop} {s t : Part I}
    (sub : Within s t) : Within (enabled origin s) (enabled origin t) := by
  rintro r ⟨u,h,k⟩
  exact ⟨u,h,fun i v => sub i (k i v)⟩

/-- 删除任意分书或任意一项外给证据后，原来的一个实际见证仍是见证。
    固定的公共量、受诊者等可以直接放进所有输入。 -/
theorem restrict_model {origin : Law A → Part I → Prop} {s t : Part I}
    {x y m : Part A} (sub : Within s t) (less : Within x y)
    (h : fits (enabled origin t) y m) : fits (enabled origin s) x m :=
  ⟨fun a h' => h.1 a (less a h'),fun r hr => h.2 r (source_mono sub r hr)⟩

theorem blocked_mono {origin : Law A → Part I → Prop} {s t : Part I}
    {x y : Part A} (sub : Within s t) (less : Within x y)
    (h : Bad (enabled origin s) x) : Bad (enabled origin t) y :=
  fun ⟨m,e⟩ => h ⟨m,restrict_model sub less e⟩

/-- 局部检验可传入全部资料，也可只保留该书组可读项。对于全表极小输入，
    只要丢了一项就不可能再受阻。域外输入与有模型因此能分开记录。 -/
theorem projection_iff {full small : Part A → Prop} {x : Part A}
    (minimal : MinimalBad full x) (mono : ∀ u v, Within u v → full u → full v)
    (sound : ∀ u, small u → full u) (readable : Part A) :
    small (fun a => x a ∧ readable a) ↔ small x ∧ Within x readable := by
  let y : Part A := fun a => x a ∧ readable a
  have eq (all : Within x readable) : y = x :=
    funext fun a => propext ⟨fun k => k.1,fun k => ⟨k,all a k⟩⟩
  change small y ↔ _
  constructor
  · intro h
    have sub := ((Joint.minimal_iff mono x).mp minimal).2 y (fun _ k => k.1) (sound y h)
    have all : Within x readable := fun a k => (sub a k).2
    exact ⟨eq all ▸ h, all⟩
  · rintro ⟨h,all⟩
    exact (eq all).symm ▸ h

/-- 任意预先选定的一族检验。可指定书数上限，也可预定几个具体书组。 -/
def Detects (domain full : Part A → Prop) (fail : Part I → Part A → Prop)
    (tests : Part I → Prop) :=
  ∀ x, domain x → full x → ∃ s, tests s ∧ fail s x

/-- 全域的“每例至少有一组能发现”恰好化为极小输入表的逐行覆盖。
    一份输入上各个书组可以有不同的局部见证，无须同取一个补全。 -/
theorem detection_iff {domain full cores : Part A → Prop}
    {fail : Part I → Part A → Prop}
    (inside : ∀ c, cores c → domain c ∧ full c)
    (complete : ∀ x, domain x → full x → Covered cores x)
    (grow : ∀ s x y, Within x y → fail s x → fail s y) (tests : Part I → Prop) :
    Detects domain full fail tests ↔ ∀ c, cores c → ∃ s, tests s ∧ fail s c := by
  have covered := (Irredundance.Queries.positive_iff inside).mpr
    (fun x h => complete x h.1 h.2) (fun x => ∃ s, tests s ∧ fail s x)
    (fun x y le ⟨s,t,k⟩ => ⟨s,t,grow s x y le k⟩)
  simpa only [Detects,and_imp] using covered.symm

/-- 一份资料有多条证明时，只须计划中的一个书组包含其中一条所需的全部出处。
    若只保留档案选中的一条，会把可替代来源误算为必需。 -/
theorem schedule_iff {domain full cores : Part A → Prop}
    {fail : Part I → Part A → Prop} (routes : Part A → Part I → Prop)
    (inside : ∀ c, cores c → domain c ∧ full c)
    (complete : ∀ x, domain x → full x → Covered cores x)
    (grow : ∀ s x y, Within x y → fail s x → fail s y)
    (family : ∀ c, cores c → ∀ s, fail s c ↔ Covered (routes c) s)
    (tests : Part I → Prop) :
    Detects domain full fail tests ↔
      ∀ c, cores c → ∃ s, tests s ∧ ∃ t, routes c t ∧ Within t s := by
  rw [detection_iff inside complete grow]
  exact forall_congr' fun c => forall_congr' fun hc =>
    exists_congr fun s => and_congr_right fun _ => family c hc s

/-- 上界靠逐行覆盖，下界只需一行能避开所有更小的书组。 -/
theorem sharp_width {domain full cores : Part A → Prop}
    {fail : Part I → Part A → Prop} (size : Part I → Nat) (k : Nat)
    (inside : ∀ c, cores c → domain c ∧ full c)
    (complete : ∀ x, domain x → full x → Covered cores x)
    (grow : ∀ s x y, Within x y → fail s x → fail s y)
    (upper : ∀ c, cores c → ∃ s, size s ≤ k ∧ fail s c)
    (lower : ∃ c, cores c ∧ ∀ s, fail s c → k ≤ size s) (n : Nat) :
    Detects domain full fail (fun s => size s ≤ n) ↔ k ≤ n := by
  rw [detection_iff inside complete grow]
  constructor
  · intro cover
    obtain ⟨c,hc,h⟩ := lower
    obtain ⟨s,hs,hit⟩ := cover c hc
    exact Nat.le_trans (h s hit) hs
  · intro bound c hc
    obtain ⟨s,hs,hit⟩ := upper c hc
    exact ⟨s,Nat.le_trans hs bound,hit⟩

/-- 要求至少选一项，且已禁者不能入选。允许多选，不把未提当作禁令。 -/
def choice (must : Prop) (ban : A → Prop) :=
  ∃ allow : A → Prop, (must → ∃ a, allow a) ∧ ∀ a, ban a → ¬allow a

theorem choice_iff (must : Prop) (ban : A → Prop) :
    ¬choice must ban ↔ must ∧ ∀ a, ban a := by
  constructor
  · intro h
    refine ⟨Classical.byContradiction (fun no =>
      h ⟨fun _ => False,fun hm => (no hm).elim,fun _ _ e => e⟩),?_⟩
    intro a
    exact Classical.byContradiction fun no =>
      h ⟨fun x => ¬ban x,fun _ => ⟨a,no⟩,fun _ b n => n b⟩
  · rintro ⟨m,b⟩ ⟨_,take,ok⟩
    obtain ⟨a,e⟩ := take m
    exact ok a (b a) e

/-- 在一条指定的证明中，要求选择的来源、阻挡每个候选的来源都齐备才会失败。
    这里以并集计出处，同一本书用几次仍只计一次。多条独立路线须再作析取。 -/
theorem choice_sources (demand : Part I) (blocks : A → Part I) (s : Part I) :
    ¬choice (Within demand s) (fun a => Within (blocks a) s) ↔
      Within (fun i => demand i ∨ ∃ a, blocks a i) s := by
  rw [choice_iff]
  constructor
  · rintro ⟨d,b⟩ i (p|⟨a,q⟩)
    · exact d i p
    · exact b a i q
  · intro h
    exact ⟨fun i p => h i (.inl p),fun a i p => h i (.inr ⟨a,p⟩)⟩

/-- 三书的一次决定。汗和下分别是两个候选，允许但不强制兼选。
    三项均已成立时无解；逐撤任何一项都有实际选择。 -/
theorem three_claims (request sweatBan purgeBan : Prop) :
    choice request (fun b : Bool => if b then sweatBan else purgeBan) ↔
    ¬(request ∧ sweatBan ∧ purgeBan) := by
  rw [← Classical.not_not (a := choice _ _), choice_iff]
  simp [Bool.forall_bool, and_comm]

/-- 无须新理论沿用旧表的构造或算法。只要任一可行解释都能恢复同次的
    选择要求和每项阻挡，恢复要求本身就排除了这种输入。 -/
theorem preserved_block {M : Type} (valid : M → Prop) (allow : M → A → Prop)
    (must : ∀ m, valid m → ∃ a, allow m a)
    (blocked : ∀ m, valid m → ∀ a, ¬allow m a) : ¬∃ m, valid m := by
  rintro ⟨m,h⟩
  obtain ⟨a,ha⟩ := must m h
  exact blocked m h a ha

/-- 原称的释义只有另证能投回本次观察，才会与该观察的明否相抵。
    若不作投射，原称和明否可同立。 -/
theorem same_observation (synchronize : Prop) :
    (∃ label observed : Prop, label ∧ ¬observed ∧
      (synchronize → label → observed)) ↔ ¬synchronize := by
  constructor
  · rintro ⟨_,_,h,n,lift⟩ yes
    exact n (lift yes h)
  · exact fun n => ⟨True,False,True.intro,id,fun y => (n y).elim⟩

/-- 所有新投射都由同一个已成立的判断触发。 -/
def additions (key : A) (out : Part A) (r : Law A) :=
  ∃ a, out a ∧ r = ⟨[key],some a⟩

def supplement (rules : Law A → Prop) (key : A) (out x : Part A) (a : A) :=
  x a ∨ Derived rules x key ∧ out a

/-- 启用条件按旧闭包判断一次足够。若原来不能触发，旧最小闭包本身
    满足新增项，故循环解释不能凭空制造观察。这里比较存在性。 -/
theorem single_trigger (rules : Law A → Prop) (key : A) (out x : Part A) :
    Bad (joined rules (additions key out)) x ↔ Bad rules (supplement rules key out x) := by
  apply not_congr
  constructor
  · rintro ⟨m,h⟩
    have base : fits rules x m := ⟨h.1,fun r hr => h.2 r (.inl hr)⟩
    refine ⟨m,⟨?_,base.2⟩⟩
    rintro a (given|⟨on,added⟩)
    · exact base.1 a given
    obtain ⟨b,e,v⟩ := h.2 ⟨[key],some a⟩ (.inr ⟨a,added,rfl⟩)
      (by simpa [contains] using least base on)
    exact Option.some.inj e ▸ v
  · rintro ⟨m,h⟩
    have base : fits rules x m := ⟨fun a hx => h.1 a (.inl hx),h.2⟩
    by_cases on : Derived rules x key
    · refine ⟨m,base.1,?_⟩
      rintro r (hr|⟨a,hout,rfl⟩)
      · exact base.2 r hr
      · exact fun _ => ⟨a,rfl,h.1 a (.inr ⟨on,hout⟩)⟩
    · have k := canonical ((joint_iff _ _).mp ⟨m,base⟩)
      refine ⟨_,k.1,?_⟩
      rintro r (hr|⟨a,_,rfl⟩)
      · exact k.2 r hr
      · exact fun ready => (on (ready key (by simp))).elim

/-- 新候选由一次触发的支持，与旧障碍中不能被这次投射补足的部分相并。
    旧族可以含输入的直接肯否对，让补入后越出原域的情形也有证书。 -/
def replacement (triggers old : Part A → Prop) (out : Part A) (u : Part A) :=
  ∃ t c, triggers t ∧ old c ∧ u = (fun a => t a ∨ c a ∧ ¬out a)

theorem replacement_iff {rules : Law A → Prop} {key : A} {out x : Part A}
    {triggers old : Part A → Prop}
    (start : Derived rules x key ↔ Covered triggers x)
    (prior : Bad rules (supplement rules key out x) ↔ Covered old (supplement rules key out x)) :
    Bad (joined rules (additions key out)) x ↔
      Covered old x ∨ Covered (replacement triggers old out) x := by
  rw [single_trigger,prior]
  constructor
  · rintro ⟨c,hc,sub⟩
    by_cases on : Derived rules x key
    · obtain ⟨t,ht,kt⟩ := start.mp on
      have rest := (Irredundance.remaining_iff c x out).mp
        (fun i hi => (sub i hi).imp_right And.right)
      exact .inr ⟨_,⟨t,c,ht,hc,rfl⟩,fun i h => h.elim (kt i) (rest i)⟩
    · exact .inl ⟨c,hc,fun a h => (sub a h).elim id (fun z => (on z.1).elim)⟩
  · rintro (⟨c,hc,sub⟩|⟨_,⟨t,c,ht,hc,rfl⟩,sub⟩)
    · exact ⟨c,hc,fun a h => .inl (sub a h)⟩
    · have on := start.mpr ⟨t,ht,fun i hi => sub i (.inl hi)⟩
      have full := (Irredundance.remaining_iff c x out).mpr (fun i hi => sub i (.inr hi))
      exact ⟨c,hc,fun i hi => (full i hi).imp_right fun h => ⟨on,h⟩⟩

end MedicalHarness.Unified.Constellation
