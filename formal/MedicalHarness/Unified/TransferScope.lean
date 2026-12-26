import MedicalHarness.Unified.CrossInference

/-! 同一对应须对所有来源、接收方和备用证据同时有效。
    按已有单向传递的精确模型像比较，研究分别忘去两端的部位等实参会漏掉什么。 -/
namespace MedicalHarness.Unified.TransferScope
open MedicalHarness.Global MedicalHarness.Unified.CrossInference

variable {K I J : Type}

/-- 两端各只见一种编码。按“有一对代表可接”允许传递。
    把取值相同误作所指相同，可能多出联系。 -/
def pooled (r : K → K → Prop) (s : K → I) (t : K → J) (a b : K) :=
  ∃ x y, s x = s a ∧ t y = t b ∧ r x y

def merge (d : Data K) (s : K → I) (t : K → J) :=
  {d with translate := pooled d.translate s t}

theorem retained (d : Data K) (s : K → I) (t : K → J) (b : K) :
    d.need b → (merge d s t).need b := by
  rintro (h|⟨c,h|⟨a,r,e⟩⟩)
  · exact .inl h
  · exact .inr ⟨c,.inl h⟩
  · exact .inr ⟨c,.inr ⟨a,⟨a,b,rfl,rfl,r⟩,e⟩⟩

/-- 限这个单向片段，精确刻画多出来的一项必然判断。
    任何一个真正可用的来源、本地证据或独立结论都足以阻止误报“新收窄”。 -/
theorem false_gain_iff (d : Data K) (s : K → I) (t : K → J) (b : K) :
    Gain d.Fits (merge d s t).Fits (fun m => m.target b) (fun m => m.target b) ↔
    d.context b ∧ ¬d.independent b ∧ ¬d.own b ∧ ¬d.shared b ∧
    ∃ a x y, d.source a ∧ s x = s a ∧ t y = t b ∧ d.translate x y := by
  rw [gain_iff,Data.open_iff,Data.exact_forced]
  constructor
  · rintro ⟨n,h⟩
    rcases h with h|⟨c,h|⟨a,⟨x,y,i,j,r⟩,ha⟩⟩
    · exact (n (.inl h)).elim
    · exact (n (.inr ⟨c,.inl h⟩)).elim
    exact ⟨c,fun h => n (.inl h),fun h => n (.inr ⟨c,.inl h⟩),
      fun h => n (.inr ⟨c,.inr h⟩),a,x,y,ha,i,j,r⟩
  · rintro ⟨c,n,m,l,a,x,y,ha,i,j,r⟩
    refine ⟨?_,.inr ⟨c,.inr ⟨a,⟨x,y,i,j,r⟩,ha⟩⟩⟩
    rintro (h|⟨_,h|h⟩)
    · exact n h
    · exact m h
    · exact l h

/-- 原来合法、合并后消失的联合回答。允许答案依赖，直接比较整个函数。 -/
theorem lost_iff (d : Data K) (s : K → I) (t : K → J) :
    (∃ ans, (∃ m, d.Fits m ∧ m.target = ans) ∧
      ¬∃ m, (merge d s t).Fits m ∧ m.target = ans) ↔
    ∃ b, Gain d.Fits (merge d s t).Fits (fun m => m.target b) (fun m => m.target b) := by
  constructor
  · rintro ⟨ans,h,n⟩
    have covers := (d.exact_projection ans).mp h
    apply Classical.byContradiction
    intro no
    apply n
    apply ((merge d s t).exact_projection ans).mpr
    intro b hb
    apply covers b
    exact Classical.byContradiction fun miss =>
      no ⟨b,(gain_iff _ _ _ _).mpr ⟨(d.open_iff b).mpr miss,
        ((merge d s t).exact_forced b).mpr hb⟩⟩
  · rintro ⟨b,g⟩
    rw [gain_iff,Data.open_iff,Data.exact_forced] at g
    exact ⟨d.need,⟨_,d.inhabited,rfl⟩,
      fun h => g.1 (((merge d s t).exact_projection _).mp h b g.2)⟩

/-- 在允许单一来源、逐个接收方单独查问的域上，要求一套固定的编码。 -/
def Preserves (r : K → K → Prop) (s : K → I) (t : K → J) :=
  ∀ d : Data K, d.translate = r → ∀ ans,
    (∃ m, d.Fits m ∧ m.target = ans) ↔ ∃ m, (merge d s t).Fits m ∧ m.target = ans

/-- 两组编码可用的充要条件是各自只合并具有相同有向联系的来源或接收项。
    必要性取只在一个源点发出证据、没有备用来源的试验。 -/
theorem preserves_iff (r : K → K → Prop) (s : K → I) (t : K → J) :
    Preserves r s t ↔
    (∀ x a, s x = s a → r x = r a) ∧
    (∀ y b, t y = t b → (fun x => r x y) = (fun x => r x b)) := by
  constructor
  · intro ok
    have reflect (x y a b : K) (i : s x = s a) (j : t y = t b) (e : r x y) : r a b := by
      let d : Data K := ⟨(· = a),r,fun _ => False,(· = b),fun _ => False⟩
      have h := (ok d rfl d.need).mp ⟨_,d.inhabited,rfl⟩
      have forced : (merge d s t).need b :=
        .inr ⟨rfl,.inr ⟨a,⟨x,y,i,j,e⟩,rfl⟩⟩
      have present := ((merge d s t).exact_projection _).mp h b forced
      rcases present with h|⟨_,h|⟨k,edge,hk⟩⟩
      · exact h.elim
      · exact h.elim
      exact (show k = a from hk) ▸ (show r k b from edge)
    exact ⟨fun x a e => funext fun b => propext
      ⟨reflect x b a b e rfl,reflect a b x b e.symm rfl⟩,
      fun y b e => funext fun x => propext
        ⟨reflect x y x b rfl e,reflect x b x y rfl e.symm⟩⟩
  · rintro ⟨rows,cols⟩ d rfl ans
    have e : merge d s t = d := by
      have same : pooled d.translate s t = d.translate := by
        funext a b
        apply propext
        constructor
        · rintro ⟨x,y,i,j,h⟩
          rw [rows x a i] at h
          exact (congrFun (cols y b j) a) ▸ h
        · exact fun h => ⟨a,b,rfl,rfl,h⟩
      simp [merge,same]
    rw [e]

/-- 对应表的行、列本身给出可达到的最粗区分。
    只描述允许哪一方向转用，不把任一病例的结果写进编码。 -/
theorem profiles (r : K → K → Prop) : Preserves r r (fun y x => r x y) :=
  (preserves_iff _ _ _).mpr ⟨fun _ _ => id,fun _ _ => id⟩

/-- 仅当两端都能区分每个所指时，相等接续才在整个试验域上保真。 -/
theorem identity_iff (s : K → I) (t : K → J) :
    Preserves Eq s t ↔ Function.Injective s ∧ Function.Injective t := by
  rw [preserves_iff]
  constructor
  · exact fun ⟨h,k⟩ =>
      ⟨fun {x a} e => (congrFun (h x a e) a).mpr rfl,
       fun {y b} e => (congrFun (k y b e) y).mp rfl⟩
  · rintro ⟨h,k⟩
    exact ⟨fun x a e => by rw [h e],fun y b e => by rw [k e]⟩

/-- 分部后只在本部位转用。独立给证和其他支持都可另行保留。 -/
def body (limited pain own other : K → Prop) : Data K :=
  ⟨limited,Eq,own,pain,other⟩

theorem site_iff (limited pain own other : K → Prop) (b : K) :
    let d := body limited pain own other
    Gain d.Fits (merge d (fun _ => ()) id).Fits (fun m => m.target b) (fun m => m.target b) ↔
    pain b ∧ ¬other b ∧ ¬own b ∧ ¬limited b ∧ ∃ a, a ≠ b ∧ limited a := by
  dsimp only
  rw [false_gain_iff]
  constructor
  · rintro ⟨p,n,o,no,a,_,_,e,_⟩
    exact ⟨p,n,o,fun h => no ⟨b,rfl,h⟩,a,fun h => no ⟨a,h,e⟩,e⟩
  · rintro ⟨p,n,o,l,a,_,e⟩
    refine ⟨p,n,o,?_,a,b,b,e,rfl,rfl,rfl⟩
    rintro ⟨k,(rfl : k = b),z⟩
    exact l z

/-- 不同部位可以被赋予相反的活动状况。没有任何“未记即否”的前提。 -/
theorem site_witness (a b : K) (ab : a ≠ b) :
    let d := body (· = a) (fun _ => True) (fun _ => False) (fun _ => False)
    d.Fits d.minimal ∧ (merge d (fun _ => ()) id).Fits (merge d (fun _ => ()) id).minimal ∧
    Gain d.Fits (merge d (fun _ => ()) id).Fits (fun m => m.target b) (fun m => m.target b) := by
  exact ⟨Data.inhabited _,Data.inhabited _,
    (site_iff _ _ _ _ _).mpr ⟨trivial,id,id,ab.symm,a,ab,rfl⟩⟩

/-- 若另一来源已经能在同一所指独立补齐，加入额外来源不会产生严格增益。
    这里只要求原、新两组对每个接收端能补齐的内容一样多。 -/
theorem parallel_evidence (d e : Data K)
    (more : ∀ k, d.source k → e.source k) (same : e.translate = d.translate)
    (covers : ∀ a b, e.source a → e.translate a b → d.own b ∨ d.shared b)
    (given : e.own = d.own) (ctx : e.context = d.context)
    (other : e.independent = d.independent) (ans : K → Prop) :
    (∃ m, d.Fits m ∧ m.target = ans) ↔ ∃ m, e.Fits m ∧ m.target = ans := by
  rw [Data.exact_projection,Data.exact_projection]
  have eq : d.need = e.need := by
    funext b
    simp only [Data.need,given,ctx,other]
    apply propext
    constructor
    · rintro (h|⟨c,h|⟨a,r,i⟩⟩)
      · exact .inl h
      · exact .inr ⟨c,.inl h⟩
      exact .inr ⟨c,.inr ⟨a,same.symm ▸ r,more a i⟩⟩
    · rintro (h|⟨c,h|⟨a,r,i⟩⟩)
      · exact .inl h
      · exact .inr ⟨c,.inl h⟩
      exact .inr ⟨c,covers _ _ i r⟩
  rw [eq]

/-- 把相反的两项事实要求施于同一所指。无其他约束的片段中给出相容的充要条件。
    反向取最小的肯定事实集合，允许同行的其他信息未定。 -/
theorem opposite_iff (yes no : K → Prop) :
    (∃ holds : K → Prop, (∀ a, yes a → holds a) ∧ (∀ b, no b → ¬holds b)) ↔
    ¬∃ a, yes a ∧ no a := by
  constructor
  · exact fun ⟨_,p,n⟩ ⟨a,h,k⟩ => n a k (p a h)
  · exact fun n => ⟨yes,fun _ => id,fun a h k => n ⟨a,k,h⟩⟩

/-- 两次观察在试设下分别要求肯定与否定。撤一项或分开时点，各给一个补全。 -/
theorem opposite_pair (a b : K) (positive negative : Prop) :
    (∃ holds : K → Prop, (positive → holds a) ∧ (negative → ¬holds b)) ↔
    ¬ (positive ∧ negative ∧ a = b) := by
  constructor
  · exact fun ⟨_,p,n⟩ ⟨i,j,e⟩ => n j (e ▸ p i)
  · exact fun n => ⟨fun x => positive ∧ a = x,fun h => ⟨h,rfl⟩,
      fun j h => n ⟨h.1,j,h.2⟩⟩

section Switches
variable {A M : Type}

/-- 只向固定背景追加要求。撤去要求沿用原见证，不依赖求解时选中的模型。 -/
def On (base : M → Prop) (test : A → M → Prop) (active : A → Prop) (m : M) :=
  base m ∧ ∀ i, active i → test i m

theorem restrict {base : M → Prop} {test : A → M → Prop}
    {u v : A → Prop} {m : M} (h : ∀ i, v i → u i)
    (ok : On base test u m) : On base test v m :=
  ⟨ok.1,fun i e => ok.2 i (h i e)⟩

/-- 加一条就不可能；去掉这条、保留其他全部仍有见证。
    这两个端点刻画全部读法组合的相容性，不假设各条独立。 -/
theorem one_conflict (base : M → Prop) (test : A → M → Prop) (a : A)
    (bad : ¬∃ m, On base test (· = a) m)
    (ok : ∃ m, On base test (· ≠ a) m) (v : A → Prop) :
    (∃ m, On base test v m) ↔ ¬v a := by
  constructor
  · rintro ⟨m,h⟩ hit
    exact bad ⟨m,restrict (fun i (e : i = a) => e.symm ▸ hit) h⟩
  · intro n
    obtain ⟨m,h⟩ := ok
    exact ⟨m,restrict (fun i e (f : i = a) => n (f ▸ e)) h⟩

/-- 极小给证的全部变化。对每一种固定开关选择，求必须保留的项。
    第一前提查同时撤去所有可省项仍能推出；
    第二前提用反模型挡住每个不可省项的删除。 -/
theorem exact_inputs {E : Type} (base : M → Prop) (test : A → M → Prop)
    (evidence : E → M → Prop) (q : M → Prop) (v : A → Prop)
    (required : E → Prop)
    (yes : ∀ m, On base test v m → (∀ i, required i → evidence i m) → q m)
    (no : ∀ i, required i → ∃ m, On base test v m ∧
      (∀ j, j ≠ i → evidence j m) ∧ ¬q m)
    (keep : E → Prop) :
    (∀ m, On base test v m → (∀ i, keep i → evidence i m) → q m) ↔
    ∀ i, required i → keep i := by
  constructor
  · intro all i r
    obtain ⟨m,ok,rest,missing⟩ := no i r
    exact Classical.byContradiction fun n =>
      missing (all m ok fun j k => rest j fun e => n (e ▸ k))
  · exact fun sub m ok h => yes m ok fun i r => h i (sub i r)

/-- 某条附加律恰好替代一项外给证据时，须核验开这一条的推导、
    全开时非空和只关这一条时仍有反模型。 -/
theorem one_support (base : M → Prop) (test : A → M → Prop) (q : M → Prop) (a : A)
    (all : ∃ m, On base test (fun _ => True) m)
    (yes : ∀ m, On base test (· = a) m → q m)
    (no : ∃ m, On base test (· ≠ a) m ∧ ¬q m) (v : A → Prop) :
    Forced (On base test v) q ↔ v a := by
  obtain ⟨m,hm⟩ := all
  obtain ⟨p,hp,n⟩ := no
  exact ⟨fun f => Classical.byContradiction fun miss =>
    n (f.2 p (restrict (fun i e (z : i = a) => miss (z ▸ e)) hp)),
    fun h => ⟨⟨m,restrict (fun _ _ => trivial) hm⟩,
      fun _ ok => yes _ (restrict (fun i (e : i = a) => e.symm ▸ h) ok)⟩⟩

end Switches
end MedicalHarness.Unified.TransferScope
