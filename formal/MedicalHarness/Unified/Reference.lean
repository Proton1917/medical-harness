import MedicalHarness.Global.Interpretation.Columns

/-! 同一患者上的不同受事。先确定哪些词位可以共用，再问哪些判断允许共同补全。
    用原表的带符号整数作为已绑定的判断。数值仅供定位。 -/
namespace MedicalHarness.Unified.Reference
open MedicalHarness.Global MedicalHarness.Global.Joint

variable {X I K : Type}

/-- 一次输入在某处可给肯定、明否或不记录。同一键在同一输入只能取一种读数。 -/
def Faithful (use : X → I → Prop) (obs : X → I → Option Bool) (key : I → K) :=
  ∃ read : X → K → Option Bool, ∀ x i, use x i → read x (key i) = obs x i

/-- 共同可问时的读数冲突恰好阻止合并。每处各有模型并不足够。 -/
theorem faithful_iff (use : X → I → Prop) (obs : X → I → Option Bool) (key : I → K) :
    Faithful use obs key ↔
    ∀ x i j, use x i → use x j → key i = key j → obs x i = obs x j := by
  constructor
  · rintro ⟨read,h⟩ x i j a b e
    rw [← h _ _ a,← h _ _ b,e]
  · intro agree
    classical
    let occurs := fun x k => ∃ i, use x i ∧ key i = k
    refine ⟨fun x k => if h : occurs x k then obs x (Classical.choose h) else none,?_⟩
    intro x i a
    have h : occurs x (key i) := ⟨i,a,rfl⟩
    simp only [dif_pos h]
    exact agree x _ i (Classical.choose_spec h).1 a (Classical.choose_spec h).2

/-- 有逐对区分见证时，保真的任意编码至少区分全部这些受事。用受事本身可达到。 -/
theorem minimum_slots (use : X → I → Prop) (obs : X → I → Option Bool)
    (sep : ∀ i j, i ≠ j → ∃ x, use x i ∧ use x j ∧ obs x i ≠ obs x j) :
    Faithful use obs (id : I → I) ∧
      ∀ key : I → K, Faithful use obs key ↔ Function.Injective key := by
  refine ⟨⟨obs,fun _ _ _ => rfl⟩,?_⟩
  intro key
  rw [faithful_iff]
  constructor
  · intro h i j same
    apply Classical.byContradiction
    intro d
    obtain ⟨x,a,b,c⟩ := sep i j d
    exact c (h x i j a b same)
  · intro h x i j _ _ same
    exact congrArg (obs x) (h same)

/-- 若固定每个旧词分别编码，所指不同的两个位置仅给一处肯定即可区分。 -/
theorem singleton_test (obs : X → I → Option Bool)
    (single : ∀ i, ∃ x, obs x i = some true ∧ ∀ j, i ≠ j → obs x j = none) (key : I → K) :
    Faithful (fun _ _ => True) obs key ↔ Function.Injective key := by
  refine (minimum_slots _ obs ?_).2 key
  intro i j d
  obtain ⟨x,yes,no⟩ := single i
  exact ⟨x,trivial,trivial,by rw [yes,no j d]; simp⟩

/-! 规则末端的八个问题。把某题的正面或明否补入，须不影响任何前件、析取、时序或共用量。
    这里用附加约束的保持表达后面三类要求。 -/

def QueryAnswers (rules : Law Int → Prop) (given : Int → Prop)
    (extra : (Int → Prop) → Prop) (q : Int → Prop) (v : Int → Bool) :=
  ∃ m, fits rules given m ∧ Replay.consistent m ∧ extra m ∧
    ∀ a, q a → (v a = true → m a) ∧ (v a = false → m (-a))

def fill (m q : Int → Prop) (v : Int → Bool) (z : Int) :=
  m z ∨ (q z ∧ v z = true) ∨ (q (-z) ∧ v (-z) = false)

theorem fill_consistent {m q : Int → Prop} {v : Int → Bool}
    (ok : Replay.consistent m) (oriented : ∀ a, q a → ¬q (-a))
    (free : ∀ a, q a → ¬m (-a)) (keep : ∀ a, q a → m a → v a = true) :
    Replay.consistent (fill m q v) := by
  intro a y n
  unfold fill at y n
  rw [Int.neg_neg] at n
  rcases y with y | ⟨p,i⟩ | ⟨p,i⟩ <;> rcases n with n | ⟨r,j⟩ | ⟨r,j⟩
  · exact ok a y n
  · exact free _ r (by simpa using y)
  · exact Bool.noConfusion ((keep a r y).symm.trans j)
  · exact free _ p n
  · exact oriented _ p r
  · exact Bool.noConfusion (i.symm.trans j)
  · exact Bool.noConfusion ((keep _ p n).symm.trans i)
  · exact Bool.noConfusion (j.symm.trans i)
  · exact oriented _ r p

/-- 一个无任选末端的见证给出整行支持。所有强制肯定同时保留，其余答案可以独立补齐。 -/
theorem answers_exact {rules : Law Int → Prop} {given m q : Int → Prop}
    {extra : (Int → Prop) → Prop}
    (model : fits rules given m) (ok : Replay.consistent m) (aux : extra m)
    (oriented : ∀ a, q a → ¬q (-a)) (free : ∀ a, q a → ¬m (-a))
    (endpoints : ∀ r, rules r → ∀ a ∈ r.needs, ¬q a ∧ ¬q (-a))
    (indep : ∀ n, (∀ a, ¬q a → ¬q (-a) → (n a ↔ m a)) → extra m → extra n)
    (must : ∀ a, q a → m a → Derived rules given a) (v : Int → Bool) :
    QueryAnswers rules given extra q v ↔ (∀ a, q a → m a → v a = true) := by
  constructor
  · rintro ⟨n,f,c,_,answer⟩ a h y
    cases e : v a with
    | true => rfl
    | false => exact (c a (least f (must a h y)) ((answer a h).2 e)).elim
  · intro keep
    have outside : ∀ a, ¬q a → ¬q (-a) → (fill m q v a ↔ m a) := by
      intro a p r
      simp [fill,p,r]
    refine ⟨fill m q v,⟨fun a h => .inl (model.1 a h),?_⟩,
      fill_consistent ok oriented free keep,indep _ outside aux,?_⟩
    · intro r hr active
      obtain ⟨b,e,w⟩ := model.2 r hr (fun a h =>
        (outside a (endpoints r hr a h).1 (endpoints r hr a h).2).mp (active _ h))
      exact ⟨b,e,.inl w⟩
    · intro a ha
      exact ⟨fun e => .inr (.inl ⟨ha,e⟩),fun e =>
        .inr (.inr (by rw [Int.neg_neg]; exact ⟨ha,e⟩))⟩

/-- 一行的联合答案是所有包含必答集的向量。两行可能相交，比较整行仍能恢复必答集。 -/
def Support (need : I → Bool) (v : I → Bool) :=
  ∀ i, need i = true → v i = true

theorem support_order (a b : I → Bool) :
    (∀ v, Support a v → Support b v) ↔ Support b a :=
  ⟨fun h => h a (fun _ x => x),fun h _ g i e => g i (h i e)⟩

theorem support_eq (a b : I → Bool) :
    (∀ v, Support a v ↔ Support b v) ↔ a = b := by
  constructor
  · intro h
    funext i
    have s := ((support_order a b).mp (fun v => (h v).mp)) i
    have t := ((support_order b a).mp (fun v => (h v).mpr)) i
    cases p : a i <;> cases r : b i <;> simp_all
  · rintro rfl v
    exact Iff.rfl

/-- 任意把输入压缩为一个状态再读整行答案的办法，都须保留必答集的区分。 -/
theorem minimum_answer_code (need : X → I → Bool) (key : X → K) :
    (∃ read : K → (I → Bool) → Prop, ∀ x v, read (key x) v ↔ Support (need x) v) ↔
    (∀ x y, key x = key y → need x = need y) := by
  constructor
  · rintro ⟨read,h⟩ x y e
    apply (support_eq _ _).mp
    intro v
    exact (h x v).symm.trans (by rw [e]; exact h y v)
  · intro same
    refine ⟨fun k v => ∃ x, key x = k ∧ Support (need x) v,?_⟩
    intro x v
    exact ⟨fun ⟨y,e,h⟩ => same y x e ▸ h,fun h => ⟨x,rfl,h⟩⟩

/-! 固定上工、见肝病、脾旺、四季适用及心题域。
    按《金匮》与吴氏相应句的前件，仅看先实脾、勿补脾与受邪则死的三项强制读数。 -/

def effects (s h : Option Bool) :=
  (s == some true, s == some false, h == some true)

/-- 共用一项时，前两种受事的正项必同步。分开可以一处肯定而另一处明否。 -/
theorem false_synchrony :
    (∀ x, (effects x x).1 = (effects x x).2.2) ∧
    (¬∃ x, effects x x = effects (some false) (some true)) ∧
    (¬∃ x, effects x x = effects (some true) none) := by
  refine ⟨fun _ => rfl,?_,?_⟩ <;> rintro ⟨_|(_|_),h⟩ <;> contradiction

/-- 心本脏实际受邪与“心不受邪”对齐时恰多出一个合取拒绝条件。
    a 表示心题域，h 是给出的受邪证据，r 是同次实际受邪。 -/
theorem actual_iff (a h : Prop) :
    (∃ r : Prop, (a → ¬r) ∧ (h → r)) ↔ ¬(a ∧ h) :=
  ⟨fun ⟨_,n,p⟩ b => n b.1 (p b.2),fun b => ⟨h,fun s t => b ⟨s,t⟩,id⟩⟩

/-- 同一心题域下心与脾的受事分开，脾受邪仍有模型。
    若硬把心的受邪前件等同脾的受邪前件，便不再有这个模型。 -/
theorem spleen_not_heart :
    (∃ s h : Prop, s ∧ ¬h ∧ (∃ r : Prop, (True → ¬r) ∧ (h → r))) ∧
    ¬(∃ r : Prop, (True → ¬r) ∧ (True → r)) :=
  ⟨⟨True,False,trivial,id,(actual_iff _ _).mpr (fun x => x.2)⟩,
    fun b => (actual_iff _ _).mp b ⟨trivial,trivial⟩⟩

/-- 对接五十六难的两条有向关系必须分别说明“王”与不受的对象。
    未给脾受肝邪这一关系时，即使另一脏不受，也不能迫出例外。 -/
theorem exception_transfer (season actor strong resistant : Prop) :
    (∀ w n stop : Prop, (strong → w) → (resistant → n) →
      (actor → w → n → season → stop) → stop) ↔ actor ∧ strong ∧ resistant ∧ season := by
  constructor
  · intro h
    have b := h strong resistant (actor ∧ strong ∧ resistant ∧ season)
      id id (fun a w n s => ⟨a,w,n,s⟩)
    exact b
  · rintro ⟨a,w,n,s⟩ w' n' stop p q use
    exact use a (p w) (q n) s

/-- 在基础全部前提下可独立启用多条对应。只留一条便已强制，唯独撤去此条便有正反
    两个模型，则所有中间选择的答案只取决于这一条。明列最强选项下的存在见证。 -/
theorem switch_exact (fitsCase : X → Prop) (bridge : I → X → Prop)
    (key : I) (q : X → Prop)
    (full : ∃ x, fitsCase x ∧ ∀ i, bridge i x)
    (single : ∀ x, fitsCase x → bridge key x → q x)
    (drop : ∃ x, fitsCase x ∧ (∀ i, i ≠ key → bridge i x) ∧ ¬q x)
    (use : I → Prop) :
    let admissible := fun x => fitsCase x ∧ ∀ i, use i → bridge i x
    (∃ x, admissible x ∧ q x) ∧
    ((∃ x, admissible x ∧ ¬q x) ↔ ¬use key) := by
  obtain ⟨x,b,w⟩ := full
  obtain ⟨y,d,h,n⟩ := drop
  refine ⟨⟨x,⟨b,fun i _ => w i⟩,single x b (w key)⟩,?_,?_⟩
  · rintro ⟨z,⟨g,p⟩,t⟩ e
    exact t (single z g (p key e))
  · intro absent
    exact ⟨y,⟨d,fun i hi => h i (fun e => absent (e ▸ hi))⟩,n⟩

/-- 规则不生产某项输入时，可以从见证中删掉这项未给的补值。
    若连带删去其独有后件，只须逐条证明它们已无可用前件。 -/
theorem forget_unused {rules : Law I → Prop} {given m : I → Prop}
    (ok : fits rules given m) (removeKey : I → Prop)
    (notGiven : ∀ i, given i → ¬removeKey i)
    (notProduced : ∀ r, rules r → ∀ i, r.gives = some i → removeKey i →
      ∃ a ∈ r.needs, removeKey a) :
    fits rules given (fun i => m i ∧ ¬removeKey i) := by
  refine ⟨fun i h => ⟨ok.1 i h,notGiven i h⟩,?_⟩
  intro r hr fire
  obtain ⟨i,e,p⟩ := ok.2 r hr (fun a k => (fire a k).1)
  refine ⟨i,e,p,?_⟩
  intro drop
  obtain ⟨a,k,d⟩ := notProduced _ hr i e drop
  exact (fire a k).2 d

end MedicalHarness.Unified.Reference
