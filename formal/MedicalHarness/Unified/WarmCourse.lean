import MedicalHarness.Global.Books.WB.Stages
import MedicalHarness.Studies.WB03G
import MedicalHarness.Studies.WB03H

/-! 温邪上受的有界读法，时间及事件数不设上界。每个标志是一次病机事件，
    允许同时多项。未在观察中出现的事件不因沉默而被排除。
    只研究王氏顺传、逆传解释下的指定线路，不作全书的必要分期。 -/
namespace MedicalHarness.Unified.WarmCourse

open MedicalHarness.Global.Books.WB
open MedicalHarness.Studies MedicalHarness.Studies.WBCore

abbrev Times := Nat → Prop

/-- 保留既有 Stages 中的不治、俱急和肺病逆传标志。 -/
structure Conditions where
  upperUntreated : Times := fun _ => False
  middleUntreated : Times := fun _ => False
  urgent : Times := fun _ => False
  reverse : Times := fun _ => False

/-- 共同事件。选取肺受邪、胃脾受邪、包络内陷、下部湿阻和瘀血五类。
    t = 0 为本次外感初受。后续肺事件限于肺经气分支。 -/
structure Process where
  lung : Times
  stomach : Times
  sac : Times
  damp : Times
  stasis : Times
  conditions : Conditions := {}

/-- 吴氏投影保留心包标记，故可分辨上焦的两条来路。 -/
structure Positions where
  upper : Times
  middle : Times
  lower : Times
  sac : Times
  conditions : Conditions := {}

structure Layers where
  wei : Times
  qi : Times
  ying : Times
  blood : Times

def places (p : Process) : Positions :=
  ⟨fun t => p.lung t ∨ p.sac t, p.stomach, fun t => p.damp t ∨ p.stasis t, p.sac,
    p.conditions⟩

def layers (p : Process) : Layers :=
  ⟨fun t => t = 0 ∧ p.lung t, fun t => (0 < t ∧ p.lung t) ∨ p.stomach t ∨ p.damp t,
    p.sac,p.stasis⟩

def Later (a : Times) (t : Nat) := ∃ u, t < u ∧ a u
def Earlier (a : Times) (t : Nat) := ∃ u, u < t ∧ a u

/-- 四项条件和原有传变律同方向。未治不由缺少处置记录推出。 -/
structure Moves (c : Conditions) (u m l s : Times) : Prop where
  upper : ∀ t, u t → c.upperUntreated t → Later m t
  middle : ∀ t, m t → c.middleUntreated t → Later l t
  urgent : ∀ t, c.urgent t → u t ∧ m t
  reverse : ∀ t, c.reverse t → Later s t

/-- 仅对循上、中、下的下行支要求下部事件有中部前驱。 -/
structure Common (p : Process) : Prop where
  onset : p.lung 0
  entry : ∀ t, p.stomach t → 0 < t
  inward : ∀ t, p.sac t → 0 < t
  via : ∀ t, p.damp t ∨ p.stasis t → Earlier p.stomach t
  moves : Moves p.conditions (fun t => p.lung t ∨ p.sac t) p.stomach
    (fun t => p.damp t ∨ p.stasis t) p.sac

structure Located (w : Positions) : Prop where
  onset : w.upper 0
  entry : ∀ t, w.middle t → 0 < t
  inward : ∀ t, w.sac t → 0 < t ∧ w.upper t
  via : ∀ t, w.lower t → Earlier w.middle t
  moves : Moves w.conditions w.upper w.middle w.lower w.sac

/-- 血分只问湿热久而入血一支。气前驱不必紧邻，也不要求每一气分事件终至血分。 -/
structure Phased (y : Layers) : Prop where
  onset : ∀ t, y.wei t ↔ t = 0
  entry : ∀ t, y.qi t → 0 < t
  inward : ∀ t, y.ying t → 0 < t
  via : ∀ t, y.blood t → Earlier y.qi t

theorem positions_sound {p : Process} (h : Common p) : Located (places p) :=
  ⟨Or.inl h.onset,h.entry,fun t s => ⟨h.inward t s,Or.inr s⟩,h.via,h.moves⟩

theorem layers_sound {p : Process} (h : Common p) : Phased (layers p) := by
  refine ⟨fun t => ⟨And.left,fun e => ⟨e,e.symm ▸ h.onset⟩⟩,?_,h.inward,?_⟩
  · rintro t (⟨a,_⟩|m|d)
    · exact a
    · exact h.entry _ m
    · obtain ⟨u,lt,v⟩ := h.via t (.inl d)
      exact Nat.lt_trans (h.entry _ v) lt
  · intro t b
    obtain ⟨u,lt,v⟩ := h.via t (.inr b)
    exact ⟨u,lt,.inr (.inl v)⟩

/-- 不预置分层答案。给任意位置史，把下部事件全取湿阻就有一个扩充。 -/
theorem recover_positions (w : Positions) :
    (∃ p, Common p ∧ places p = w) ↔ Located w := by
  constructor
  · rintro ⟨p,h,rfl⟩
    exact positions_sound h
  · intro h
    let p : Process := ⟨w.upper,w.middle,w.sac,w.lower,fun _ => False,w.conditions⟩
    have up : (fun t => w.upper t ∨ w.sac t) = w.upper :=
      funext fun t => propext ⟨fun e => e.elim id (fun s => (h.inward t s).2),Or.inl⟩
    have low : (fun t => w.lower t ∨ False) = w.lower := by simp
    refine ⟨p,⟨h.onset,h.entry,fun t s => (h.inward t s).1,
      fun t e => h.via _ (e.resolve_right id),?_⟩,?_⟩
    · simpa only [p,up,low] using h.moves
    · simp only [places,p,up,low]

/-- 任意允许的分层史也能实现。选气分事件落在胃脾，选无额外未治条件的见证。 -/
theorem recover_layers (y : Layers) :
    (∃ p, Common p ∧ layers p = y) ↔ Phased y := by
  constructor
  · rintro ⟨p,h,rfl⟩
    exact layers_sound h
  · intro h
    let p : Process := ⟨fun t => t = 0,y.qi,y.ying,fun _ => False,y.blood,{}⟩
    have w : (fun t => t = 0 ∧ t = 0) = y.wei := by
      funext t
      exact propext (by simp [h.onset])
    have q : (fun t => (0 < t ∧ t = 0) ∨ y.qi t ∨ False) = y.qi := by
      funext t
      exact propext (by simp; omega)
    refine ⟨p,⟨rfl,h.entry,h.inward,fun _ e => h.via _ (e.resolve_left id),?_⟩,?_⟩
    · exact ⟨fun _ _ f => f.elim,fun _ _ f => f.elim,fun _ f => f.elim,fun _ f => f.elim⟩
    · simp only [layers,p,w,q]

/-- 两份完整局部病程只按实际事件对齐。心包另有上焦路径，不能把它硬作气分。 -/
structure Link (w : Positions) (y : Layers) : Prop where
  sac : y.ying = w.sac
  stomach : ∀ t, w.middle t → y.qi t
  lung : ∀ t, 0 < t → w.upper t → y.qi t ∨ w.sac t
  source : ∀ t, y.qi t → w.upper t ∨ w.middle t ∨ w.lower t
  low : ∀ t, w.lower t → y.qi t ∨ y.blood t
  stasis : ∀ t, y.blood t → w.lower t

theorem aligned (p : Process) : Link (places p) (layers p) := by
  refine ⟨rfl,fun _ m => .inr (.inl m),?_,?_,?_,fun _ b => .inr b⟩
  · rintro t a (l|s)
    · exact .inl (.inl ⟨a,l⟩)
    · exact .inr s
  · rintro t (⟨_,l⟩|m|d)
    · exact .inl (.inl l)
    · exact .inr (.inl m)
    · exact .inr (.inr (.inl d))
  · rintro t (d|b)
    · exact .inl (.inr (.inr d))
    · exact .inr b

/-- 同时给全两边的事件时，最充实的扩充在当时即可计算，无需查以后的诊次。 -/
def fill (w : Positions) (y : Layers) : Process :=
  ⟨fun t => w.upper t ∧ (t = 0 ∨ y.qi t),w.middle,w.sac,
    fun t => w.lower t ∧ y.qi t,y.blood,w.conditions⟩

/-- 同时给两家完整历史的精确像。按时间逐点拼合，但严格前驱及未来见证一起保留。 -/
theorem maximal_image (w : Positions) (y : Layers) :
    (∃ p, Common p ∧ places p = w ∧ layers p = y ∧
      (∀ t, p.damp t ↔ w.lower t ∧ y.qi t) ∧
      (∀ t, p.lung t ↔ w.upper t ∧ (t = 0 ∨ y.qi t))) ↔ Located w ∧ Phased y ∧ Link w y := by
  constructor
  · rintro ⟨p,h,rfl,rfl,_,_⟩
    exact ⟨positions_sound h,layers_sound h,aligned p⟩
  · rintro ⟨a,b,c⟩
    let p := fill w y
    have up : (fun t => p.lung t ∨ p.sac t) = w.upper := by
      funext t
      apply propext
      refine ⟨fun e => e.elim And.left (fun s => (a.inward _ s).2),?_⟩
      intro u
      by_cases z : t = 0
      · exact .inl ⟨u,.inl z⟩
      exact (c.lung t (Nat.pos_of_ne_zero z) u).imp (fun q => ⟨u,.inr q⟩) id
    have lo : (fun t => p.damp t ∨ p.stasis t) = w.lower := by
      funext t
      exact propext ⟨fun e => e.elim And.left (c.stasis _),
        fun l => (c.low _ l).imp (fun q => ⟨l,q⟩) id⟩
    have initial : p.lung 0 := ⟨a.onset,.inl rfl⟩
    have first : (fun t => t = 0 ∧ p.lung t) = y.wei :=
      funext fun t => propext ⟨fun e => (b.onset _).mpr e.1,
        fun v => by obtain rfl := (b.onset _).mp v; exact ⟨rfl,initial⟩⟩
    have air : (fun t => (0 < t ∧ p.lung t) ∨ p.stomach t ∨ p.damp t) = y.qi := by
      funext t
      apply propext
      constructor
      · rintro (⟨h,_,e⟩|m|d)
        · exact e.resolve_left (Nat.ne_of_gt h)
        · exact c.stomach t m
        · exact d.2
      · intro q
        rcases c.source t q with u|m|l
        · exact .inl ⟨b.entry _ q,u,.inr q⟩
        · exact .inr (.inl m)
        · exact .inr (.inr ⟨l,q⟩)
    refine ⟨p,⟨initial,a.entry,fun t s => (a.inward t s).1,?_,?_⟩,?_,?_,
      fun _ => Iff.rfl,fun _ => Iff.rfl⟩
    · change ∀ t, (fun t => p.damp t ∨ p.stasis t) t → Earlier w.middle t
      rw [lo]
      exact a.via
    · rw [up,lo]
      exact a.moves
    · unfold places
      rw [up,lo]
      rfl
    · unfold layers
      rw [first,air]
      change Layers.mk y.wei y.qi w.sac y.blood = y
      rw [← c.sac]

theorem joint_image (w : Positions) (y : Layers) :
    (∃ p, Common p ∧ places p = w ∧ layers p = y) ↔ Located w ∧ Phased y ∧ Link w y := by
  constructor
  · rintro ⟨p,h,rfl,rfl⟩
    exact ⟨positions_sound h,layers_sound h,aligned p⟩
  · intro h
    obtain ⟨p,a,b,c,_,_⟩ := (maximal_image w y).mpr h
    exact ⟨p,a,b,c⟩

/-- 接回原工程三焦语义。对照只问温病，未取另有伤寒的实例。 -/
def intoOld (w : Positions) : Stages.History where
  warm := True
  cold := False
  initial k := k = "手太阴"
  region t k := (k = "上焦" ∧ w.upper t) ∨ (k = "中焦" ∧ w.middle t) ∨
    (k = "下焦" ∧ w.lower t) ∨ (k = "心包" ∧ w.sac t)
  untreated t k := (k = "上焦" ∧ w.conditions.upperUntreated t) ∨
    (k = "中焦" ∧ w.conditions.middleUntreated t)
  urgent := w.conditions.urgent
  lungReverse := w.conditions.reverse

theorem old_sound {w : Positions} (h : Located w) : Stages.theory (intoOld w) := by
  simp [Stages.theory,Stages.moves,intoOld]
  exact ⟨h.onset,h.moves.upper,h.moves.middle,h.moves.urgent,h.moves.reverse⟩

/-- 王氏逆传读法使吴氏肺病逆传标志在另一家强制将来有营事件。
    若此路线的下焦瘀血出现，还能定位早于该时刻的中焦气分交点。 -/
theorem cross_time {p : Process} (h : Common p) (t : Nat) :
    ((places p).conditions.reverse t → Later (layers p).ying t) ∧
    ((layers p).blood t → ∃ u, 0 < u ∧ u < t ∧ (places p).middle u ∧ (layers p).qi u) ∧
    ((places p).middle t → (places p).conditions.middleUntreated t →
      ∃ v, t < v ∧ (places p).lower v ∧ ((layers p).qi v ∨ (layers p).blood v)) := by
  refine ⟨h.moves.reverse t,?_,?_⟩
  · intro b
    obtain ⟨u,e,m⟩ := h.via t (.inr b)
    exact ⟨u,h.entry _ m,e,m,(aligned p).stomach _ m⟩
  · intro m c
    obtain ⟨v,e,l⟩ := h.moves.middle t m c
    exact ⟨v,e,l,(aligned p).low v l⟩

/-- 若把卷二原读的起讫也解释作同一顺传支上两个严格相反的端点，就不能同立。 -/
theorem endpoints {p : Process} (h : Common p) {t : Nat} (l : (places p).lower t) :
    0 < t ∧ ¬ t < 0 ∧ 2 ≤ t := by
  obtain ⟨u,a,m⟩ := h.via _ l
  have b := h.entry _ m
  omega

/-- 跨诊规则不依赖诊次间隔。统一拉长时距后仍可实现任意下行事件。
    取初受、俱急、不治两段及逆传同给以测试兼容，逆传时刻可在下行之前或之后。 -/
def exampleAt (u v k : Nat) (clot : Prop) : Process where
  lung t := t = 0 ∨ t = u
  stomach t := t = u
  sac t := t = k
  damp t := t = v ∧ ¬clot
  stasis t := t = v ∧ clot
  conditions :=
    { upperUntreated := (· = 0), middleUntreated := (· = u),
      urgent := (· = u), reverse := (· = 0) }

theorem example_ok (u v k : Nat) (clot : Prop) (a : 0 < u) (b : u < v) (c : 0 < k) :
    Common (exampleAt u v k clot) := by
  refine ⟨.inl rfl,?_,?_,?_,⟨?_,?_,?_,?_⟩⟩
  · rintro t (rfl : t = u)
    exact a
  · rintro t (rfl : t = k)
    exact c
  · rintro t (⟨e,_⟩|⟨e,_⟩) <;> exact ⟨u,by simpa [e] using b,rfl⟩
  · rintro t _ (rfl : t = 0)
    exact ⟨u,a,rfl⟩
  · rintro t _ (rfl : t = u)
    exact ⟨v,b,(Classical.em clot).elim (fun h => .inr ⟨rfl,h⟩) (fun h => .inl ⟨rfl,h⟩)⟩
  · rintro t (rfl : t = u)
    exact ⟨.inl (.inr rfl),rfl⟩
  · rintro t (rfl : t = 0)
    exact ⟨k,c,rfl⟩

/-- 两种下焦过程具有完全相同的位置史，血分答案不同。 -/
theorem same_positions :
    ∃ p q, Common p ∧ Common q ∧ places p = places q ∧
      (places p).lower 2 ∧ (layers p).qi 2 ∧ (∀ t, ¬(layers p).blood t) ∧
      (layers q).blood 2 := by
  refine ⟨exampleAt 1 2 3 False,exampleAt 1 2 3 True,
    example_ok _ _ _ _ (by decide) (by decide) (by decide),
    example_ok _ _ _ _ (by decide) (by decide) (by decide),?_⟩
  simp [places,layers,exampleAt]

/-- 气分仍在时，可以是中焦续见，也可以是下部湿阻。 -/
theorem same_layers :
    ∃ p q, Common p ∧ Common q ∧ layers p = layers q ∧
      (places p).lower 2 ∧ ¬(places q).lower 2 := by
  let p := exampleAt 1 2 3 False
  have ok := example_ok 1 2 3 False (by decide) (by decide) (by decide)
  let q : Process := ⟨fun t => t = 0,(layers p).qi,(layers p).ying,
    fun _ => False,(layers p).blood,{}⟩
  refine ⟨p,q,ok,⟨rfl,(layers_sound ok).entry,(layers_sound ok).inward,
    fun _ h => (layers_sound ok).via _ (h.resolve_left id),?_⟩,?_,.inl ⟨rfl,id⟩,?_⟩
  · exact ⟨fun _ _ f => f.elim,fun _ _ f => f.elim,fun _ f => f.elim,fun _ f => f.elim⟩
  · simp only [q,layers,p,exampleAt]
    congr 1 <;> funext t <;> apply propext <;> simp <;> grind
  · simp [q,p,layers,places,exampleAt]

/-- 当肺与心包同现，且胃脾也见气分，两家完整投影仍不能辨有无肺的余邪。 -/
theorem not_identified :
    ∃ p q, Common p ∧ Common q ∧ places p = places q ∧ layers p = layers q ∧
      p.lung 1 ∧ ¬q.lung 1 := by
  let p := exampleAt 1 2 1 True
  let q := { p with lung := fun t => t = 0 }
  have ok : Common p := example_ok _ _ _ _ (by decide) (by decide) (by decide)
  have up : (fun t => q.lung t ∨ q.sac t) = (fun t => p.lung t ∨ p.sac t) := by
    simp [p,q,exampleAt]
  refine ⟨p,q,ok,⟨rfl,ok.entry,ok.inward,ok.via,?_⟩,?_,?_,.inr rfl,by decide⟩
  · rw [up]
    exact ok.moves
  · unfold places
    rw [up]
  · simp only [q,layers,p,exampleAt]
    congr 1 <;> funext t <;> apply propext <;> simp <;> grind

/-- 任意部分观察可以同时约束整段病程。可表达某些时段的明否、相对先后，
    也可以对未记录的时段不加任何要求。 -/
theorem completion (obs : Positions → Prop) (signs : Layers → Prop) :
    (∃ p, Common p ∧ obs (places p) ∧ signs (layers p)) ↔
    ∃ w y, Located w ∧ Phased y ∧ obs w ∧ signs y ∧ Link w y := by
  constructor
  · rintro ⟨p,h,a,b⟩
    exact ⟨places p,layers p,positions_sound h,layers_sound h,a,b,aligned p⟩
  · rintro ⟨w,y,h,j,a,b,c⟩
    obtain ⟨p,hp,rfl,rfl⟩ := (joint_image w y).mpr ⟨h,j,c⟩
    exact ⟨p,hp,a,b⟩

/-- 时段内明确排除所有中焦事件才与这条下焦瘀血路线相抵。
    局部证据可分开满足，留一个未访的中间时点就可能补全。 -/
theorem prior_gap (v : Nat) (room : 2 ≤ v) :
    (∃ w, Located w ∧ ¬ Earlier w.middle v) ∧
    (∃ y, Phased y ∧ y.blood v) ∧
    ¬(∃ p, Common p ∧ ¬ Earlier (places p).middle v ∧ (layers p).blood v) ∧
    (∀ u, 0 < u → u < v → ∃ p, Common p ∧ (layers p).blood v ∧
      ∀ t, (places p).middle t ↔ t = u) := by
  refine ⟨⟨_,positions_sound (example_ok v (v+1) 1 False (by omega) (by omega)
    (by decide)),?_⟩,⟨_,layers_sound (example_ok 1 v 1 True (by decide) (by omega)
    (by decide)),rfl,trivial⟩,?_,?_⟩
  · rintro ⟨t,lt,(rfl : t = v)⟩
    exact Nat.lt_irrefl _ lt
  · rintro ⟨p,h,n,b⟩
    exact n (h.via _ (.inr b))
  · intro u a b
    exact ⟨_,example_ok u v 1 True a b (by decide),⟨rfl,trivial⟩,fun _ => Iff.rfl⟩

/-- 初受后只取一次逆传，或初受外解，两种完整走法都相容。
    不曾记录下行本身不选择哪种走法。 -/
def direct (r : Prop) : Process where
  lung := (· = 0)
  sac t := t = 1 ∧ r
  stomach _ := False
  damp _ := False
  stasis _ := False
  conditions := { reverse := fun t => t = 0 ∧ r }

theorem direct_ok (r : Prop) :
    Common (direct r) ∧ ((layers (direct r)).ying 1 ↔ r) ∧
    (∀ t, ¬(places (direct r)).middle t) ∧ (∀ t, ¬(layers (direct r)).qi t) := by
  refine ⟨⟨rfl,fun _ f => f.elim,?_,fun _ f => f.elim False.elim False.elim,
    ⟨fun _ _ f => f.elim,fun _ _ f => f.elim,fun _ f => f.elim,?_⟩⟩,?_,?_,?_⟩
  · rintro t ⟨e,_⟩
    exact e.symm ▸ (by decide : 0 < 1)
  · rintro t ⟨e,h⟩
    exact ⟨1,by omega,rfl,h⟩
  · simp [layers,direct]
  · exact fun _ => id
  · simp [layers,direct]; exact fun _ h => Nat.ne_of_gt h

/-- 任何要求全部入营前必有气分事件的翻译都会损失这条独立允许的路线。 -/
theorem cannot_require_qi :
    ¬(∀ p, Common p → ∀ t, (layers p).ying t → Earlier (layers p).qi t) := by
  intro all
  obtain ⟨h,a,_,n⟩ := direct_ok True
  obtain ⟨t,_,q⟩ := all _ h 1 (a.mpr trivial)
  exact n t q

/-- 王氏伏气先血后气若指首个血分在所有气分之前，须另立范围。
    排除所有向本理论保留这两项证据的翻译，不只是某个指定见证。 -/
theorem latent_obstruction {A : Type} (m : A → Process) (a : A) (t : Nat)
    (current : (layers (m a)).blood t) (before : ¬ Earlier (layers (m a)).qi t) :
    ¬∀ x, Common (m x) := fun all => before ((layers_sound (all a)).via t current)

/-- 第55条和第66条各有前件才能按分注标出事件。两条可以属于不同病程。 -/
def recorded (notes : Nat → List String) (p : Process) :=
  (∀ t, matchesPath WB03G.paths[0] (notes t) →
    (places p).upper t ∧ (places p).middle t ∧ p.damp t) ∧
  (∀ t, matchesPath WB03H.paths[3] (notes t) → p.stasis t)

theorem lower_notes {p : Process} (h : Common p) {d : Nat → List String} (r : recorded d p)
    (t : Nat) :
    (matchesPath WB03G.paths[0] (d t) → (places p).lower t ∧ (layers p).qi t) ∧
    (matchesPath WB03H.paths[3] (d t) → (places p).lower t ∧ (layers p).blood t ∧
       ∃ u, 0 < u ∧ u < t ∧ (places p).middle u ∧ (layers p).qi u) :=
  ⟨fun a => ⟨.inl (r.1 t a).2.2,.inr (.inr (r.1 t a).2.2)⟩,
    fun b => ⟨.inr (r.2 t b),r.2 t b,(cross_time h t).2.1 (r.2 t b)⟩⟩

theorem recorded_image (d : Nat → List String) (w : Positions) (y : Layers) :
    (∃ p, Common p ∧ places p = w ∧ layers p = y ∧ recorded d p) ↔
    Located w ∧ Phased y ∧ Link w y ∧
    (∀ t, matchesPath WB03G.paths[0] (d t) → w.upper t ∧ w.middle t ∧ w.lower t ∧ y.qi t) ∧
    (∀ t, matchesPath WB03H.paths[3] (d t) → y.blood t) := by
  constructor
  · rintro ⟨p,h,rfl,rfl,r⟩
    exact ⟨positions_sound h,layers_sound h,aligned p,
      fun t a => ⟨(r.1 t a).1,(r.1 t a).2.1,(lower_notes h r t).1 a⟩,r.2⟩
  · rintro ⟨a,b,c,f,g⟩
    obtain ⟨p,h,rfl,rfl,m,_⟩ := (maximal_image w y).mpr ⟨a,b,c⟩
    exact ⟨p,h,rfl,rfl,fun t e => ⟨(f t e).1,(f t e).2.1,(m t).mpr (f t e).2.2⟩,g⟩

def diffuse : Process :=
  { exampleAt 1 2 3 False with lung := (· ≤ 2), stomach := fun t => t = 1 ∨ t = 2 }

theorem diffuse_live :
    Common diffuse ∧ (∀ t, ¬(layers diffuse).blood t) ∧
    (places diffuse).upper 2 ∧ (places diffuse).middle 2 ∧ (places diffuse).lower 2 := by
  refine ⟨⟨by simp [diffuse],?_,?_,?_,⟨?_,?_,?_,?_⟩⟩,?_,.inl (by simp [diffuse]),.inr rfl,.inl ⟨rfl,id⟩⟩
  all_goals simp [diffuse,exampleAt,Earlier,Later,layers]
  all_goals first | grind | exact ⟨1,by decide,.inl rfl⟩ | (intro t _ e; exact ⟨1,by omega,.inl rfl⟩)

/-- 经对齐的两份完整前件分别有时序见证。本例只在 t=2 有文字记录。 -/
theorem records_live :
    recorded (fun t => if t = 2 then WB03G.paths[0].needs else []) diffuse ∧
    recorded (fun t => if t = 2 then WB03H.paths[3].needs else []) (exampleAt 1 2 3 True) ∧
    matchesPath WB03G.paths[0] ["湿温久羁","三焦弥漫","神昏窍阻","少腹硬满","大便不下"] ∧
    matchesPath WB03H.paths[3] ["久痢","带瘀血","肛中气坠","腹中不痛"] := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,by decide,by decide⟩
  all_goals
    intro t
    by_cases e : t = 2
    · subst t
      simp only [if_true,places,diffuse,exampleAt]
      decide
    · simp only [if_neg e]
      intro f
      exfalso
      revert f
      decide

theorem fill_recovers {w : Positions} {y : Layers} (a : Located w) (b : Phased y)
    (c : Link w y) :
    Common (fill w y) ∧ places (fill w y) = w ∧ layers (fill w y) = y := by
  obtain ⟨p,h,rfl,rfl,d,l⟩ := (maximal_image w y).mpr ⟨a,b,c⟩
  have e : fill (places p) (layers p) = p := by
    have ed := funext fun t => propext (d t)
    have el := funext fun t => propext (l t)
    unfold fill
    rw [← ed,← el]
    rfl
  rw [e]
  exact ⟨h,rfl,rfl⟩

theorem maximal_lift (p : Process) (t : Nat) :
    (p.lung t → (fill (places p) (layers p)).lung t) ∧
    (p.damp t → (fill (places p) (layers p)).damp t) :=
  ⟨fun l => ⟨.inl l,(Nat.eq_zero_or_pos t).imp id (fun g => .inl ⟨g,l⟩)⟩,
    fun d => ⟨.inl d,.inr (.inr d)⟩⟩

def Agree (n : Nat) (a b : Times) := ∀ t, t ≤ n → (a t ↔ b t)

theorem prefix_lift {w z : Positions} {y j : Layers} {n : Nat}
    (u : Agree n w.upper z.upper) (m : Agree n w.middle z.middle)
    (l : Agree n w.lower z.lower) (s : Agree n w.sac z.sac)
    (q : Agree n y.qi j.qi) (b : Agree n y.blood j.blood) :
    Agree n (fill w y).lung (fill z j).lung ∧ Agree n (fill w y).stomach (fill z j).stomach ∧
    Agree n (fill w y).sac (fill z j).sac ∧ Agree n (fill w y).damp (fill z j).damp ∧
    Agree n (fill w y).stasis (fill z j).stasis :=
  ⟨fun t h => and_congr (u t h) (or_congr Iff.rfl (q t h)),m,s,
    fun t h => and_congr (l t h) (q t h),b⟩

end MedicalHarness.Unified.WarmCourse
