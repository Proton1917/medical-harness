import MedicalHarness.Unified.CrossInference

/-! 同一对应须对所有来源、接收方和备用证据同时有效。
    按已有单向传递的精确模型像比较，研究分别忘去两端的部位等实参会漏掉什么。 -/
namespace MedicalHarness.Unified.TransferScope
open MedicalHarness.Global MedicalHarness.Unified.CrossInference

variable {K I J : Type}

/-- 两端各只见一种编码。按“有一对代表可接”允许传递。
    把取值相同误作所指相同，可能多出联系。 -/
def pooled (r : K → K → Prop) (s : K → I) (t : K → J) (a b : K) :=
  Core.image (Function.uncurry r) (Prod.map s t) (s a,t b)

def merge (d : Data K) (s : K → I) (t : K → J) :=
  {d with translate := pooled d.translate s t}

theorem retained (d : Data K) (s : K → I) (t : K → J) (b : K) :
    d.need b → (merge d s t).need b := by
  rintro (h|⟨c,h|⟨a,r,e⟩⟩)
  · exact .inl h
  · exact .inr ⟨c,.inl h⟩
  · exact .inr ⟨c,.inr ⟨a,⟨(a,b),r,rfl⟩,e⟩⟩

/-- 限这个单向片段，精确刻画多出来的一项必然判断。
    任何一个真正可用的来源、本地证据或独立结论都足以阻止误报“新收窄”。 -/
theorem false_gain_iff (d : Data K) (s : K → I) (t : K → J) (b : K) :
    Gain d.Fits (merge d s t).Fits (fun m => m.target b) (fun m => m.target b) ↔
    d.context b ∧ ¬d.independent b ∧ ¬d.own b ∧ ¬d.shared b ∧
    ∃ a x y, d.source a ∧ s x = s a ∧ t y = t b ∧ d.translate x y := by
  rw [gain_iff,Data.open_iff,Data.exact_forced]
  have paths : (merge d s t).shared b ↔
      ∃ a x y, d.source a ∧ s x = s a ∧ t y = t b ∧ d.translate x y :=
    ⟨fun ⟨a,⟨⟨x,y⟩,r,e⟩,h⟩ => ⟨a,x,y,h,(Prod.mk.inj e).1,(Prod.mk.inj e).2,r⟩,
      fun ⟨a,x,y,h,i,j,r⟩ => ⟨a,⟨(x,y),r,Prod.ext i j⟩,h⟩⟩
  simp only [Data.need,paths]
  dsimp only [merge]
  grind

/-- 原来合法、合并后消失的联合回答。允许答案依赖，直接比较整个函数。 -/
theorem lost_iff (d : Data K) (s : K → I) (t : K → J) :
    (∃ ans, (∃ m, d.Fits m ∧ m.target = ans) ∧
      ¬∃ m, (merge d s t).Fits m ∧ m.target = ans) ↔
    ∃ b, Gain d.Fits (merge d s t).Fits (fun m => m.target b) (fun m => m.target b) := by
  simp only [Data.exact_projection,gain_iff,Data.open_iff,Data.exact_forced]
  constructor
  · rintro ⟨ans,h,n⟩
    simp [Joint.Within] at n
    obtain ⟨b,forced,missing⟩ := n
    exact ⟨b,fun old => missing (h b old),forced⟩
  · rintro ⟨b,n,g⟩
    exact ⟨d.need,fun _ => id,fun sub => n (sub b g)⟩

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
    -- 解码器只查两端编码。单一来源、单一接收项的试验检验它会否误接。
    have test (a b : K) : pooled r s t a b ↔ r a b := by
      refine ⟨fun pair => ?_,fun edge => ⟨(a,b),edge,rfl⟩⟩
      let d : Data K := ⟨(· = a),r,fun _ => False,(· = b),fun _ => False⟩
      have h := (ok d rfl d.need).mp ⟨_,d.inhabited,rfl⟩
      have forced : (merge d s t).need b := .inr ⟨rfl,.inr ⟨a,pair,rfl⟩⟩
      have present := ((merge d s t).exact_projection _).mp h b forced
      simpa [d,Data.need,Data.shared] using present
    have det := (Core.predicate (fun _ => True) (Prod.map s t) (Function.uncurry r)).mp
      ⟨Core.image (Function.uncurry r) (Prod.map s t),fun z _ => test z.1 z.2⟩
    exact ⟨fun x a e => funext fun b => propext (det (x,b) (a,b) trivial trivial (Prod.ext e rfl)),
      fun y b e => funext fun x => propext (det (x,y) (x,b) trivial trivial (Prod.ext rfl e))⟩
  · rintro ⟨rows,cols⟩ d rfl ans
    have e : merge d s t = d := by
      have same : pooled d.translate s t = d.translate := by
        funext a b
        apply propext
        constructor
        · rintro ⟨⟨x,y⟩,h,e⟩
          obtain ⟨i,j⟩ := Prod.mk.inj e
          change d.translate x y at h
          rw [rows x a i] at h
          exact (congrFun (cols y b j) a) ▸ h
        · exact fun h => ⟨(a,b),h,rfl⟩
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
  have shared (b) : d.own b ∨ e.shared b ↔ d.own b ∨ d.shared b := by
    refine ⟨fun h => h.elim Or.inl ?_,fun h => h.imp_right ?_⟩
    · exact fun ⟨a,r,i⟩ => covers a b i r
    · exact fun ⟨a,r,i⟩ => ⟨a,same.symm ▸ r,more a i⟩
  simp only [Joint.Within,Data.need,given,ctx,other,shared]

/-- 把相反的两项事实要求施于同一所指。无其他约束的片段中给出相容的充要条件。
    反向取最小的肯定事实集合，允许同行的其他信息未定。 -/
theorem opposite_iff (yes no : K → Prop) :
    (∃ holds : K → Prop, (∀ a, yes a → holds a) ∧ (∀ b, no b → ¬holds b)) ↔
    ¬∃ a, yes a ∧ no a := by
  simpa using Core.signed yes no id

/-- 两次观察在试设下分别要求肯定与否定。撤一项或分开时点，各给一个补全。 -/
theorem opposite_pair (a b : K) (positive negative : Prop) :
    (∃ holds : K → Prop, (positive → holds a) ∧ (negative → ¬holds b)) ↔
    ¬ (positive ∧ negative ∧ a = b) := by
  simpa [and_assoc, and_left_comm, and_comm] using
    opposite_iff (fun x => x = a ∧ positive) (fun x => x = b ∧ negative)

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
  -- 在同一背景试加目标的反面，单项强制就化成单项冲突。
  obtain ⟨m,hm⟩ := all
  have live : Possible (On base test v) := ⟨m,restrict (fun _ _ => trivial) hm⟩
  obtain ⟨p,⟨b,h⟩,n⟩ := no
  have counter := one_conflict (fun x => base x ∧ ¬q x) test a
    (fun ⟨x,⟨f,d⟩,g⟩ => d (yes x ⟨f,g⟩)) ⟨p,⟨b,n⟩,h⟩ v
  classical
  rw [Forced,and_iff_right live,← Decidable.not_iff_not]
  simpa [On, and_assoc, and_left_comm, and_comm] using counter

end Switches
end MedicalHarness.Unified.TransferScope
