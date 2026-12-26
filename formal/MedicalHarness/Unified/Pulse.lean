import MedicalHarness.Global.PulseRegions

/-! 固定同一取脉点与本次处置。开放论域的每一点投到原有十一项的真假型。
    只压缩按型提问的部分，不对人数、时序或诊位作商。 -/
namespace MedicalHarness.Unified.Pulse
open Global Global.PulseRegions Global.Interpretation.Regions

structure Cell where
  a : Bool
  b : Bool
  c : Bool
  f : Bool
  n : Bool
  t : Bool
  d : Bool
  e : Bool
  i : Bool
  p : Bool
  ban : Bool
  deriving DecidableEq

abbrev Zone := Cell → Prop
variable {Ω : Type}

noncomputable def point (m : Reading Ω) (x : Ω) : Cell := by
  classical
  exact ⟨decide (m.a x), decide (m.b x), decide (m.c x),
    decide (m.floating x), decide (m.rapid x), decide (m.tight x),
    decide (m.d x), decide (m.e x), decide (m.indication x),
    decide (m.permission x), decide (m.ban x)⟩

def restore (f : Ω → Cell) : Reading Ω :=
  ⟨fun x => (f x).a, fun x => (f x).b, fun x => (f x).c,
   fun x => (f x).f, fun x => (f x).n, fun x => (f x).t,
   fun x => (f x).d, fun x => (f x).e, fun x => (f x).i,
   fun x => (f x).p, fun x => (f x).ban⟩

theorem point_restore (f : Ω → Cell) (x : Ω) : point (restore f) x = f x := by
  simp [point, restore]

def support (m : Reading Ω) : Zone := fun z => ∃ x, point m x = z

/-- 每个被选的型各用一个点，全部十一列重新解释。 -/
def realize (t : Zone) : Reading (Subtype t) := restore Subtype.val

theorem support_realize (t : Zone) : support (realize t) = t := by
  funext z
  apply propext
  simp only [support, realize, point_restore]
  exact ⟨fun ⟨x,h⟩ => h ▸ x.property, fun hz => ⟨⟨z,hz⟩,rfl⟩⟩

/-- 各项沿用原定义。数组下标从零起。 -/
def law (m : Reading Ω) : Fin 8 → Prop
  | 0 => H1 m
  | 1 => H2 m
  | 2 => H3 m
  | 3 => H4 m
  | 4 => H5 m
  | 5 => H6 m
  | 6 => H7 m
  | 7 => H8 m

/-- 在 D 非空且包含于 F 的背景下，H7 用 H6 反号表示。 -/
def test (z : Cell) : Fin 8 → Prop
  | 0 => z.b → z.a
  | 1 => z.c → z.a
  | 2 => z.b → ¬z.c
  | 3 => z.b ↔ z.f ∧ z.n
  | 4 => z.c ↔ z.f ∧ z.t
  | 5 => z.d ↔ z.f
  | 6 => z.d ↔ z.f
  | 7 => z.i ↔ z.p

def sign (j : Fin 8) (v : Bool) := if j = 6 then !v else v

theorem normalize (m : Reading Ω) (hit : ∃ x, m.d x) (sub : Included m.d m.floating)
    (j : Fin 8) (v : Bool) :
    (law m j ↔ v = true) ↔ ((∀ x, test (point m x) j) ↔ sign j v = true) := by
  have w := width m hit sub
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    cases v <;> simp [sign, law, test, point, w, H1, H2, H3, H4, H5, H6, H8, Included,
      Disjoint, Intersect, funext_iff]

/-- 同一题可以既不要求正也不要求反，同时要求两方则无模型。 -/
abbrev Signs := Fin 8 → Bool → Prop

structure Context where
  localRule : Zone
  request : Zone → Prop

def Fits (k : Context) (s : Signs) (m : Reading Ω) :=
  Rules m ∧ Included m.d m.floating ∧ (∃ x, m.d x) ∧
  (∀ x, k.localRule (point m x)) ∧
  (∀ w, k.request w → ∃ x, w (point m x)) ∧
  (∀ j v, s j v → (law m j ↔ v = true))

def allowed (k : Context) (s : Signs) (z : Cell) :=
  (z.d → z.i) ∧ (z.e → z.i) ∧ (z.ban → ¬z.p) ∧ (z.d → z.f) ∧
  k.localRule z ∧ (∀ j v, s j v → sign j v = true → test z j)

def needs (k : Context) (s : Signs) (w : Zone) :=
  w = (fun z => z.d = true) ∨ k.request w ∨
    ∃ j v, s j v ∧ sign j v ≠ true ∧ w = (fun z => ¬test z j)

def feasible (k : Context) (s : Signs) (t : Zone) :=
  Included t (allowed k s) ∧ ∀ w, needs k s w → Overlap t w


variable {k : Context} {s : Signs} {m : Reading Ω}

theorem exact_support : Fits k s m ↔ feasible k s (support m) := by
  constructor
  · rintro ⟨rules,sub,hit,localOk,req,hs⟩
    have norm j v h := (normalize m hit sub j v).mp (hs j v h)
    constructor
    · rintro _ ⟨x,rfl⟩
      have core := And.intro (rules.1 x) (And.intro (rules.2.1 x)
        (And.intro (rules.2.2 x) (sub x)))
      simp only [allowed, point, decide_eq_true_eq]
      exact ⟨core.1,core.2.1,core.2.2.1,core.2.2.2,localOk x,
        fun j v h p => (norm j v h).mpr p x⟩
    · rintro w (rfl | hw | ⟨j,v,h,n,rfl⟩)
      · obtain ⟨x,hx⟩ := hit
        exact ⟨_,⟨x,rfl⟩,by simpa [point] using hx⟩
      · obtain ⟨x,hx⟩ := req w hw
        exact ⟨_,⟨x,rfl⟩,hx⟩
      · obtain ⟨x,hx⟩ := Classical.not_forall.mp (fun a => n ((norm j v h).mp a))
        exact ⟨_,⟨x,rfl⟩,hx⟩
  · rintro ⟨ok,req⟩
    have row x := ok _ ⟨x,rfl⟩
    have witness (w : Zone) (hw : needs k s w) : ∃ x, w (point m x) := by
      obtain ⟨_,⟨x,rfl⟩,hx⟩ := req w hw
      exact ⟨x,hx⟩
    have hit : ∃ x, m.d x := by
      simpa [point] using witness _ (.inl rfl)
    have core (x : Ω) : (m.d x → m.indication x) ∧ (m.e x → m.indication x) ∧
        (m.ban x → ¬m.permission x) ∧ (m.d x → m.floating x) := by
      have r := row x
      simpa [point] using And.intro r.1 (And.intro r.2.1 (And.intro r.2.2.1 r.2.2.2.1))
    have sub : Included m.d m.floating := fun x => (core x).2.2.2
    refine ⟨⟨fun x => (core x).1,fun x => (core x).2.1,fun x => (core x).2.2.1⟩,
      sub, hit, fun x => (row x).2.2.2.2.1, fun w h => witness w (.inr (.inl h)), ?_⟩
    intro j v h
    apply (normalize m hit sub j v).mpr
    refine ⟨fun all => ?_,fun p x => (row x).2.2.2.2.2 j v h p⟩
    apply Classical.byContradiction
    intro n
    obtain ⟨x,hx⟩ := witness _ (.inr (.inr ⟨j,v,h,n,rfl⟩))
    exact hx (all x)

/-- 对整组答案量化。Q 可以检查多个见证间任意的真假依赖，但只能读出已实现的型。 -/
theorem joint_answers (k : Context) (s : Signs) (Q : Zone → Prop) :
    (∃ (X : Type) (r : Reading X), Fits k s r ∧ Q (support r)) ↔
    ∃ t, feasible k s t ∧ Q t := by
  constructor
  · exact fun ⟨_,_,h,q⟩ => ⟨_,exact_support.mp h,q⟩
  · rintro ⟨t,h,q⟩
    exact ⟨_,realize t,exact_support.mpr (by rwa [support_realize]),by rwa [support_realize]⟩

def Live (k : Context) (s : Signs) := ∃ (X : Type) (r : Reading X), Fits k s r

theorem live_iff : Live k s ↔ ∀ w, needs k s w → Overlap (allowed k s) w := by
  constructor
  · rintro ⟨_,_,fit⟩ w hw
    obtain ⟨sub,req⟩ := exact_support.mp fit
    obtain ⟨z,h,p⟩ := req w hw
    exact ⟨z,sub z h,p⟩
  · intro req
    refine ⟨_,realize (allowed k s),exact_support.mpr ?_⟩
    rw [support_realize]
    exact ⟨fun _ => id, req⟩

/-- 必然有例当且仅当至少一项非空要求的所有可用见证都落在查询区内。 -/
theorem forced_example (live : Live k s) (q : Zone) :
    (∀ (X : Type) (r : Reading X), Fits k s r → ∃ x, q (point r x)) ↔
    ∃ w, needs k s w ∧ Overlap (allowed k s) w ∧ Included (Intersect (allowed k s) w) q := by
  constructor
  · intro force
    let t := fun z => allowed k s z ∧ ¬q z
    apply Classical.byContradiction
    intro n
    have ok : feasible k s t := by
      refine ⟨fun _ h => h.1, fun w hw => ?_⟩
      apply Classical.byContradiction
      intro missing
      exact n ⟨w,hw,live_iff.mp live w hw,fun z h => Classical.byContradiction fun no =>
        missing ⟨z,⟨h.1,no⟩,h.2⟩⟩
    obtain ⟨x,hx⟩ := force _ (realize t) (exact_support.mpr (by rwa [support_realize]))
    rw [realize, point_restore] at hx
    exact x.property.2 hx
  · rintro ⟨w,hw,_,sub⟩ _ _ fit
    obtain ⟨a,r⟩ := exact_support.mp fit
    obtain ⟨_,⟨x,rfl⟩,p⟩ := r w hw
    exact ⟨x,sub _ ⟨a _ ⟨x,rfl⟩,p⟩⟩

theorem forced_every (live : Live k s) (q : Zone) :
    (∀ (X : Type) (r : Reading X), Fits k s r → ∀ x, q (point r x)) ↔
    Included (allowed k s) q := by
  constructor
  · intro force z hz
    have ok : feasible k s (allowed k s) := ⟨fun _ => id,live_iff.mp live⟩
    have h := force _ (realize _) (exact_support.mpr (by rwa [support_realize])) ⟨z,hz⟩
    rwa [realize, point_restore] at h
  · exact fun sub _ _ fit x => sub _ ((exact_support.mp fit).1 _ ⟨x,rfl⟩)


/-- 只给正向分解时，两个脉名兼见强制三特征兼见。逆推只需要在三者同见处补足。 -/
theorem local_converse (b : Included m.b (Intersect m.floating m.rapid))
    (c : Included m.c (Intersect m.floating m.tight)) :
    (Intersect m.b m.c = Intersect m.floating (Intersect m.rapid m.tight)) ↔
    ∀ x, m.floating x → m.rapid x → m.tight x → m.b x ∧ m.c x := by
  constructor
  · intro equal x f n t
    exact (congrFun equal x).mpr ⟨f,n,t⟩
  · intro back
    exact funext fun x => propext
      ⟨fun h => ⟨(b x h.1).1,(b x h.1).2,(c x h.2).2⟩,
       fun h => back x h.1 h.2.1 h.2.2⟩

/-- 固定阳明背景，分别以“排紧”和“排浮紧原称”解释第201条后支。 -/
def contrast (yang floating other : Region Ω) := Intersect yang (Only floating [other])

theorem contrast_eq_iff (yang : Region Ω) (cf : Included m.c m.floating) :
    contrast yang m.floating m.tight = contrast yang m.floating m.c ↔
    ∀ x, yang x → (m.c x ↔ m.floating x ∧ m.tight x) := by
  rw [funext_iff]
  simp [contrast, Only, Intersect]
  unfold Included at cf
  grind

/-- 名称互斥、浮数可逆及三特征同见共同区分第201条的两种读法。
    同时排除 H5。除非另证，不能从两条前件不同推出患者一定不盗汗。 -/
theorem triple_separates (yang : Region Ω) (apart : H3 m) (recover : H4 m)
    (x : Ω) (y : yang x) (f : m.floating x) (n : m.rapid x) (t : m.tight x) :
    contrast yang m.floating m.c x ∧ ¬contrast yang m.floating m.tight x ∧ ¬H5 m := by
  have b : m.b x := (congrFun (show m.b = _ from recover) x).mpr ⟨f,n⟩
  have nc := apart x b
  exact ⟨⟨y,f,fun p h => (List.mem_singleton.mp h).symm ▸ nc⟩,
    fun k => k.2.2 _ (by simp) t,
    fun full => nc ((congrFun (show m.c = _ from full) x).mpr ⟨f,t⟩)⟩

/-- 脉象信息固定后，只重选一般指征与最终许可。H8 的可扩张性恰由
    两条域与禁令的交集决定。即使只要求指征必成最终许可，条件也相同。 -/
theorem bridge_iff (m : Reading Ω) :
    (∃ i p : Region Ω, Rules {m with indication := i, permission := p} ∧ Included i p) ↔
    (∃ u : Region Ω, Rules {m with indication := u, permission := u}) := by
  constructor
  · rintro ⟨i,p,h,sub⟩
    exact ⟨p,fun x d => sub x (h.1 x d),fun x e => sub x (h.2.1 x e),h.2.2⟩
  · exact fun ⟨u,h⟩ => ⟨u,u,h,fun _ => id⟩

theorem extension_iff (m : Reading Ω) :
    (∃ u : Region Ω, Rules {m with indication := u, permission := u}) ↔
    Disjoint m.d m.ban ∧ Disjoint m.e m.ban := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨fun x d n => h.2.2 x n (h.1 x d),fun x e n => h.2.2 x n (h.2.1 x e)⟩
  · rintro ⟨d,e⟩
    exact ⟨fun x => m.d x ∨ m.e x,fun _ => Or.inl,fun _ => Or.inr,
      fun x n r => r.elim (fun a => d x a n) (fun a => e x a n)⟩


/-- 第49条的复诊例须有本病程较早的浮数以及中间的下法，禁令只落在复诊。
    用严格先后作为一项明列的时序解释。 -/
def Post (time : Event → Nat) (initial purge heavy palpitation : Region Event)
    (now : Event) :=
  heavy now ∧ palpitation now ∧
    ∃ a b, initial a ∧ purge b ∧ a.Before time b ∧ b.Before time now

theorem post_order {time : Event → Nat} {initial purge heavy palpitation : Region Event}
    {x : Event} (h : Post time initial purge heavy palpitation x) :
    ∃ a, initial a ∧ a.Before time x ∧ a ≠ x := by
  obtain ⟨_,_,a,_,ha,_,ab,bx⟩ := h
  have ax : a.Before time x := ⟨ab.1.trans bx.1,Nat.lt_trans ab.2 bx.2⟩
  exact ⟨a,ha,ax,(Event.before_scope ax).2.2.1⟩

/-- 在给定两条“可”与三条“不可”的局部背景，精确列出所有阻碍。
    χ 是同诊尺中迟的另一个读数，C 是已经和一般规则对齐的位置。
    指征与许可都允许另有来源，存在性证明不要求反推前件。 -/
theorem five_clauses (m : Reading Event) (scope chi dry : Region Event)
    (time : Event → Nat) (initial purge heavy palpitation : Region Event)
    (d : ∀ x, m.d x ↔ scope x ∧ m.a x)
    (e : ∀ x, m.e x ↔ scope x ∧ m.floating x ∧ m.rapid x)
    (ban : ∀ x, m.ban x ↔ Post time initial purge heavy palpitation x ∨
        (m.c x ∧ chi x) ∨ dry x) :
    (∃ i p : Region Event, Rules {m with indication := i, permission := p} ∧ Included i p) ↔
    ¬∃ x, scope x ∧ (m.a x ∨ (m.floating x ∧ m.rapid x)) ∧
      (Post time initial purge heavy palpitation x ∨ (m.c x ∧ chi x) ∨ dry x) := by
  rw [bridge_iff,extension_iff]
  unfold Disjoint
  constructor
  · rintro ⟨u,v⟩ ⟨x,k,(a|fn),b⟩
    · exact u x ((d x).mpr ⟨k,a⟩) ((ban x).mpr b)
    · exact v x ((e x).mpr ⟨k,fn⟩) ((ban x).mpr b)
  · intro no
    exact ⟨fun x a b => no ⟨x,((d x).mp a).1,.inl ((d x).mp a).2,(ban x).mp b⟩,
      fun x fn b => no ⟨x,((e x).mp fn).1,.inr ((e x).mp fn).2,(ban x).mp b⟩⟩

/-- 一次复诊中按两维特征解第52条，按原称解第51条。
    已知禁令和范围，新增证据中恰有 A、F与N 两种极小充分集。
    其余规则及脉名映射不作前提。 -/
theorem minimal_recheck (a f n : Prop) :
    (¬∃ aa ff nn i p : Prop, (a → aa) ∧ (f → ff) ∧ (n → nn) ∧
      (aa → i) ∧ (ff → nn → i) ∧ (i → p) ∧ ¬p) ↔ a ∨ (f ∧ n) := by
  constructor
  · intro h
    exact Classical.byContradiction fun no =>
      h ⟨a,f,n,a ∨ (f ∧ n),False,id,id,id,Or.inl,fun u v => .inr ⟨u,v⟩,no,id⟩
  · rintro y ⟨_,_,_,_,_,u,v,w,one,two,bridge,ban⟩
    exact ban (bridge (y.elim (fun h => one (u h)) (fun p => two (v p.1) (w p.2))))



/-- 将待验的反号加入原假设族。原族无解时不声称任何命题必然成立。 -/
def impose (s : Signs) (j : Fin 8) (v : Bool) : Signs :=
  fun a b => s a b ∨ (a = j ∧ b = v)

theorem forced_law (k : Context) (s : Signs) (j : Fin 8) (v : Bool) :
    (Live k s ∧ ∀ (X : Type) (r : Reading X), Fits k s r → (law r j ↔ v = true)) ↔
    (Live k s ∧ ¬ Live k (impose s j (!v))) := by
  apply and_congr_right
  intro _
  constructor
  · rintro force ⟨X,r,h⟩
    obtain ⟨a,b,c,d,e,w⟩ := h
    have pos := force X r ⟨a,b,c,d,e,fun _ _ hh => w _ _ (.inl hh)⟩
    have neg := w j (!v) (.inr ⟨rfl,rfl⟩)
    cases v <;> simp at pos neg <;> contradiction
  · rintro no X r ⟨a,b,c,d,e,w⟩
    apply Classical.byContradiction
    intro n
    apply no
    refine ⟨X,r,a,b,c,d,e,?_⟩
    rintro x y (h | ⟨rfl,rfl⟩)
    · exact w x y h
    · cases v <;> simpa using n

/-- 固定阳明、H3、H4 及浮紧的正向分解。只补给三项特征中的肯定观察。
    三项全有恰是强制触发“排浮紧”而不能触发“排紧”的最小条件。 -/
theorem least_contrast (givenF givenN givenT : Prop) :
    (∀ f n t b c : Prop, (givenF → f) → (givenN → n) → (givenT → t) →
      (b → ¬c) → (b ↔ f ∧ n) → (c → f ∧ t) →
      (f ∧ ¬c) ∧ ¬(f ∧ ¬t)) ↔ givenF ∧ givenN ∧ givenT := by
  constructor
  · intro force
    have h := force givenF givenN givenT (givenF ∧ givenN) (givenF ∧ givenT ∧ ¬givenN)
      id id id (fun fn c => c.2.2 fn.2) Iff.rfl (fun k => ⟨k.1,k.2.1⟩)
    have t : givenT := Classical.byContradiction fun missing => h.2 ⟨h.1.1,missing⟩
    exact ⟨h.1.1, Classical.byContradiction fun n => h.1.2 ⟨h.1.1,t,n⟩, t⟩
  · rintro ⟨a,d,e⟩ _ _ _ _ _ f n t apart split _
    exact ⟨⟨f a,apart (split.mpr ⟨f a,n d⟩)⟩,fun k => k.2 (t e)⟩

end MedicalHarness.Unified.Pulse

namespace MedicalHarness.Unified.Pulse
open Global Global.PulseRegions Global.Interpretation.Regions

/-- W 是同一公共参数下允许的全表局部赋值类型。每一项非空要求还可指定
    该列的其它实参。允许复制列，不在这里引入跨列计数或互斥。 -/
def project {W J : Type} (k : Context) (read : W → Cell) (cases : J → W → Prop) :
    Context where
  localRule z := k.localRule z ∧ ∃ w, read w = z
  request q := k.request q ∨ ∃ j, q = fun z => ∃ w, cases j w ∧ read w = z

/-- 全表赋值可投影到同一组十一列答案。反向取所有落在选定型集的全表赋值，
    因而各项指定病例能有自己的见证，无须误认相同型必为同一个人。 -/
theorem joint_lift {W J : Type} (k : Context) (s : Signs) (read : W → Cell)
    (cases : J → W → Prop) (Q : Zone → Prop) :
    (∃ (X : Type) (f : X → W), Fits k s (restore (read ∘ f)) ∧
      (∀ j, ∃ x, cases j (f x)) ∧ Q (support (restore (read ∘ f)))) ↔
    ∃ t, feasible (project k read cases) s t ∧ Q t := by
  constructor
  · rintro ⟨X,f,fit,rows,ans⟩
    obtain ⟨a,b,c,d,e,h⟩ := fit
    refine ⟨_,exact_support.mp ⟨a,b,c,?_,?_,h⟩,ans⟩
    · exact fun x => ⟨d x, f x, (point_restore (read ∘ f) x).symm⟩
    · rintro q (hq|⟨j,rfl⟩)
      · exact e q hq
      · obtain ⟨x,hx⟩ := rows j
        exact ⟨x,f x,hx,(point_restore (read ∘ f) x).symm⟩
  · rintro ⟨t,⟨sub,req⟩,ans⟩
    let X := {w : W // t (read w)}
    let f : X → W := Subtype.val
    have image : support (restore (read ∘ f)) = t := by
      funext z
      apply propext
      simp only [support,point_restore,Function.comp_apply]
      constructor
      · exact fun ⟨x,h⟩ => h ▸ x.property
      · intro hz
        obtain ⟨w,rfl⟩ := (sub z hz).2.2.2.2.1.2
        exact ⟨⟨w,hz⟩,rfl⟩
    refine ⟨X,f,exact_support.mpr ?_,?_,by rwa [image]⟩
    · rw [image]
      constructor
      · intro z hz
        obtain ⟨a,b,c,d,e,h⟩ := sub z hz
        exact ⟨a,b,c,d,e.1,h⟩
      · rintro q (h | h | h)
        · exact req q (.inl h)
        · exact req q (.inr (.inl (.inl h)))
        · exact req q (.inr (.inr h))
    · intro j
      obtain ⟨_,hz,w,hw,rfl⟩ := req _ (.inr (.inl (.inr ⟨j,rfl⟩)))
      exact ⟨⟨w,hz⟩,hw⟩

/-- 金鉴条件只用到无汗这一项，已足以让第221条规定例强制 H7。
    明示无汗与汗出互斥，并未假设二者穷尽全部记录。 -/
theorem mandatory_width {X : Type} (m : Reading X) (sweat noSweat : Region X)
    (guard : Included m.d noSweat) (exclusive : Disjoint sweat noSweat)
    (sub : Included m.d m.floating) (hit : ∃ x, m.d x)
    (record : Overlap m.floating sweat) : H7 m ∧ ¬ H6 m := by
  obtain ⟨x,f,h⟩ := record
  have narrow : H7 m := ⟨hit,sub,x,f,fun d => exclusive x h (guard x d)⟩
  exact ⟨narrow,narrower_not_full m narrow⟩

/-- 第51与52条“可”分层后，第276条的许可仍在。太阴与温病的归属
    分别给证，不在两个标签间引入包含。 -/
theorem independent_permission {X : Type} (m : Reading X)
    (taiyin warm : Region X) (ok : Rules m)
    (permit : Included (Intersect m.a taiyin) m.permission)
    (forbid : Included warm m.ban) : Disjoint (Intersect m.a taiyin) warm :=
  fun x h w => ok.2.2 x (forbid x w) (permit x h)

end MedicalHarness.Unified.Pulse
