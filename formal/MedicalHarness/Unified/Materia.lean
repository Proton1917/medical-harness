import MedicalHarness.Global.Books.BC

/-! 相反与同方并列。只在同剂、同一适用域、规则皆作最终决定并且要求不相抵的
试验中，才对材料对应给出限制。分开看药物记载、方中使用、传述和采纳。 -/
namespace MedicalHarness.Unified.Materia
open MedicalHarness.Global MedicalHarness.Global.Books MedicalHarness.Studies

section Graph
variable {A B I : Type}

/-- 每边取一种材料或适用条件的对应。E 标出不能同时转用的一对对应。 -/
def Compatible (E : A → B → Prop) (L : A → Prop) (R : B → Prop) :=
  ∀ a b, L a → R b → ¬E a b

/-- 保留一侧对应时，另一侧所有仍可用的对应。 -/
def Right (E : A → B → Prop) (L : A → Prop) := fun b => ∀ a, L a → ¬E a b
def Left (E : A → B → Prop) (R : B → Prop) := fun a => ∀ b, R b → ¬E a b

def Within (x y : A → Prop) := ∀ a, x a → y a

def Maximal (E : A → B → Prop) (L : A → Prop) (R : B → Prop) :=
  Compatible E L R ∧ ∀ L' R', Compatible E L' R' → Within L L' → Within R R' →
    Within L' L ∧ Within R' R

/-- 每个极大方案恰好等于互相给出的最大允许范围。 -/
theorem maximal_iff (E : A → B → Prop) (L : A → Prop) (R : B → Prop) :
    Maximal E L R ↔ L = Left E R ∧ R = Right E L := by
  constructor
  · rintro ⟨h,m⟩
    have l : Within L (Left E R) := fun a u b v => h a b u v
    have r : Within R (Right E L) := fun b v a u => h a b u v
    exact ⟨funext fun a => propext ⟨l a,
      (m _ _ (fun _ b u v => u b v) l (fun _ => id)).1 a⟩,
      funext fun b => propext ⟨r b,
      (m _ _ (fun a _ u v => v a u) (fun _ => id) r).2 b⟩⟩
  · rintro ⟨l,r⟩
    refine ⟨fun a b u v => (congrFun l a ▸ u : Left E R a) b v,?_⟩
    intro L' R' ok x y
    exact ⟨fun a u => (congrFun l a).mpr (fun b v => ok a b u (y b v)),
      fun b v => (congrFun r b).mpr (fun a u => ok a b (x a u) v)⟩

/-- 任一可行方案可扩充到极大方案，无须假设材料有限或逐味寻找补丁。 -/
theorem extend (E : A → B → Prop) (L : A → Prop) (R : B → Prop)
    (ok : Compatible E L R) :
    Within L (Left E (Right E L)) ∧ Within R (Right E L) ∧
    Maximal E (Left E (Right E L)) (Right E L) := by
  have x : Within L (Left E (Right E L)) := fun a u _ v => v a u
  refine ⟨x,fun b v a u => ok a b u v,(maximal_iff _ _ _).mpr ⟨rfl,?_⟩⟩
  exact funext fun b => propext ⟨fun v _ u => u b v,fun f a u => f a (x a u)⟩

theorem greatest_iff (E : A → B → Prop) :
    (∃ L R, Compatible E L R ∧ ∀ L' R', Compatible E L' R' → Within L' L ∧ Within R' R) ↔
    ∀ a b, ¬E a b := by
  constructor
  · rintro ⟨L,R,h,m⟩ a b
    have l := (m (fun _ => True) (fun _ => False) (fun _ _ _ v => v.elim)).1 a trivial
    have r := (m (fun _ => False) (fun _ => True) (fun _ _ u => u.elim)).2 b trivial
    exact h a b l r
  · exact fun h => ⟨fun _ => True,fun _ => True,fun a b _ _ => h a b,
      fun _ _ _ => ⟨fun _ _ => trivial,fun _ _ => trivial⟩⟩

/-- 规定某些处方情境必须可达。推荐方文与禁配之间的同指和语气由外部输入给定。
    正向为必须许可，反向为对应成立即不可许可。 -/
def Admits (must : I → Prop) (pair : I → A → B → Prop) (L : A → Prop) (R : B → Prop)
    (permit : I → Prop) :=
  (∀ i, must i → permit i) ∧ (∀ i a b, pair i a b → L a → R b → ¬permit i)

def Obstacle (must : I → Prop) (pair : I → A → B → Prop) :=
  fun a b => ∃ i, must i ∧ pair i a b

theorem joint_iff (must : I → Prop) (pair : I → A → B → Prop) (L : A → Prop) (R : B → Prop) :
    (∃ p, Admits must pair L R p) ↔ Compatible (Obstacle must pair) L R := by
  constructor
  · rintro ⟨p,pos,neg⟩ a b u v ⟨i,m,t⟩
    exact neg i a b t u v (pos i m)
  · exact fun ok => ⟨must,fun _ => id,fun i a b t u v m => ok a b u v ⟨i,m,t⟩⟩

/-- 固定材料对应时，不预填许可。列出允许的全部共同许可集合。 -/
theorem interval_iff (must : I → Prop) (pair : I → A → B → Prop) (L : A → Prop) (R : B → Prop)
    (p : I → Prop) :
    Admits must pair L R p ↔
    Within must p ∧ Within p (fun i => Compatible (pair i) L R) := by
  exact ⟨fun h => ⟨h.1,fun i v a b x y t => h.2 i a b t x y v⟩,
    fun h => ⟨h.1,fun i a b t x y v => h.2 i v a b x y t⟩⟩

/-- 把相反的指称、同剂、同一适用情境、方文最终许可、勿用最终禁止和
    两端材料对应分别作开关。许可与禁令相斥另作一项。 -/
theorem switches (opposed sameDose scope recommend forbid left right strict : Prop) :
    (∃ p n : Prop, (scope → recommend → p) ∧
      (opposed → sameDose → forbid → left → right → n) ∧ (strict → p → n → False)) ↔
      ¬(opposed ∧ sameDose ∧ scope ∧ recommend ∧ forbid ∧ left ∧ right ∧ strict) := by
  constructor
  · rintro ⟨p,n,h⟩
    grind
  · intro h
    exact ⟨scope ∧ recommend,opposed ∧ sameDose ∧ forbid ∧ left ∧ right,by grind⟩
end Graph

/-- 《本草经集注》序录下、《本草备要》草部甘草条各按原次序。 -/
def tao := ["甘遂","大戟","芫花","海藻"]
def wang := ["大戟","芫花","甘遂","海藻"]

theorem names_agree : tao.Perm wang ∧ "海藻" ∈ tao ∧ "甘遂" ∈ tao := by decide

/- 本经主药的肯否记载。不能由无毒恢复无相反。 -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem attribution :
    (BC.record 5).map (·.main.name) = some "甘草" ∧ BC.evidence 5 = some false ∧
    (BC.record 158).map (·.main.name) = some "海藻" ∧ BC.evidence 158 = some false ∧
    (BC.record 257).map (·.main.name) = some "甘遂" ∧ BC.evidence 257 = some true := by decide

theorem toxicity_not_required :
    ¬(∀ i, ∀ n, (BC.record i).map (·.main.name) = some n → n ∈ wang →
      BC.evidence 5 = some true ∨ BC.evidence i = some true) := by
  intro h
  have t := h 158 "海藻" attribution.2.2.1 (by decide)
  simp [attribution.2.1,attribution.2.2.2.1] at t

/-- 《外科正宗》卷二《瘿瘤论》三张主列，按序去掉剂量，保留甘草节。
    下列药名均按底本文字。 -/
def jade := ["海藻","貝母","陳皮","昆布","青皮","川芎","當歸","半夏","連翹","甘草節","獨活","海帶"]
def firm := ["陳皮","半夏","茯苓","甘草","石菖蒲","枳實","人參","膽南星","天花粉","桔梗",
  "川芎","當歸","貝母","香附","海藻","黃芩"]
def amber := ["琥珀","血衄","京墨","五靈脂","海帶","海藻","南星","木香","麝香"]
def half := X20.names JGMore.formsJG12A[1].drugs
def jujube := X20.names X20.jin.drugs

theorem lists :
    JGMore.formsJG12A[1].drugs[3].wording = "甘草如指大（一枚，炙）（一本作無。）" ∧
    half = ["甘遂","半夏","芍藥","甘草"] ∧
    jujube = ["芫花","甘遂","大戟"] ∧ "甘草" ∉ jujube ∧
    "甘草節" ∈ jade ∧ "甘草" ∉ jade ∧ "海藻" ∈ jade ∧
    "甘草" ∈ firm ∧ "海藻" ∈ firm ∧
    "甘草" ∉ amber ∧ "甘草節" ∉ amber ∧ "海藻" ∈ amber := by decide

theorem co_listed :
    ¬(∀ xs ∈ [jade,firm,amber], ∀ n ∈ wang, n ∈ xs → "甘草" ∉ xs) :=
  fun h => h firm (by decide) "海藻" (by decide) lists.2.2.2.2.2.2.2.2.1 lists.2.2.2.2.2.2.2.1

/-- 以药列为单位。第一个词是待查药名，第二个词保留该处制品的区别。
    首味、末味均按同一主列取，不能关联前一方的调护语。 -/
def hits (term label : String) (xs : List String) :=
  if term ∈ xs then (wang.filter fun s => s ∈ xs).map (fun s => (label,s)) else []

/-- keep 为《金匮》保留甘草。adopt 为另取汪昂转引胡洽的加味说，按所列三味加一味。 -/
def pairs (keep adopt : Bool) :=
  hits "甘草" "炙甘草" (if keep then half else half.erase "甘草") ++
  hits "甘草" "甘草" jujube ++ hits "甘草節" "甘草節" jade ++
  hits "甘草" "甘草" firm ++ hits "甘草" "甘草" amber ++
  (if adopt then hits "甘草" "甘草" ("甘草" :: jujube) else [])

def Edge (k h : Bool) (a b : String) := (a,b) ∈ pairs k h

theorem cooccurrences (k h : Bool) :
    pairs k h =
    (if k then [("炙甘草","甘遂")] else []) ++
    [("甘草節","海藻"),("甘草","海藻")] ++
    (if h then [("甘草","大戟"),("甘草","芫花"),("甘草","甘遂")] else []) := by
  cases k <;> cases h <;> decide

/-- 三种甘草记法是否承接该禁令，分别给定。求出右侧恰好不能同时保留的全部对应。 -/
def excluded (k h baked node plain : Bool) :=
  (if (k && baked) || (h && plain) then ["甘遂"] else []) ++
  (if node || plain then ["海藻"] else []) ++
  (if h && plain then ["大戟","芫花"] else [])

def selected (b n u : Bool) (a : String) :=
  (a = "炙甘草" ∧ b) ∨ (a = "甘草節" ∧ n) ∨ (a = "甘草" ∧ u)

def Outside (xs : List String) := fun a => a ∉ xs

theorem right_formula (k h b n u : Bool) (L : String → Prop)
    (hb : L "炙甘草" ↔ b) (hn : L "甘草節" ↔ n) (hu : L "甘草" ↔ u) :
    Right (Edge k h) L = Outside (excluded k h b n u) := by
  funext c
  apply propext
  unfold Right Edge Outside
  rw [cooccurrences]
  simp only [excluded, List.mem_append, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
    Bool.or_eq_true,Bool.and_eq_true]
  split <;> split <;> split <;> split <;> split <;>
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq] <;> grind

/-- 只枚举三个左侧选择，共八个输入。每个输入经双重限制都给出一个极大方案。 -/
def profiles (k h : Bool) := (([false,true].flatMap fun b =>
  [false,true].flatMap fun n => [false,true].map fun u => excluded k h b n u)).eraseDups

theorem four_ranges :
    profiles true false = [[],["海藻"],["甘遂"],["甘遂","海藻"]] ∧
    profiles false false = [[],["海藻"]] ∧
    profiles true true = [[],["甘遂","海藻","大戟","芫花"],["海藻"],["甘遂"],["甘遂","海藻"]] ∧
    profiles false true = [[],["甘遂","海藻","大戟","芫花"],["海藻"]] := by decide

theorem covered (k h : Bool) (xs : List String) :
    xs ∈ profiles k h ↔ ∃ b n u, excluded k h b n u = xs := by
  cases k <;> cases h <;> simp [four_ranges.1,four_ranges.2.1,four_ranges.2.2.1,
    four_ranges.2.2.2,Bool.exists_bool,excluded] <;> grind

theorem all_maximal (k h : Bool) (L R : String → Prop) :
    Maximal (Edge k h) L R ↔
    ∃ xs ∈ profiles k h, L = Left (Edge k h) (Outside xs) ∧ R = Outside xs := by
  classical
  constructor
  · intro m
    obtain ⟨l,r⟩ := (maximal_iff _ _ _).mp m
    have t := right_formula k h (decide (L "炙甘草")) (decide (L "甘草節"))
      (decide (L "甘草")) L (by simp) (by simp) (by simp)
    exact ⟨_,(covered _ _ _).mpr ⟨_,_,_,rfl⟩,l.trans (congrArg (Left (Edge k h)) (r.trans t)),r.trans t⟩
  · rintro ⟨xs,mem,rfl,rfl⟩
    obtain ⟨b,n,u,rfl⟩ := (covered _ _ _).mp mem
    have t := right_formula k h b n u (selected b n u)
      (by simp [selected]) (by simp [selected]) (by simp [selected])
    rw [←t]
    exact (extend _ _ (fun _ => False) (fun _ _ _ x => x.elim)).2.2

theorem no_greatest (k h : Bool) :
    ¬(∃ L R, Compatible (Edge k h) L R ∧
      ∀ L' R', Compatible (Edge k h) L' R' → Within L' L ∧ Within R' R) := by
  rw [greatest_iff]
  exact fun all => all "甘草" "海藻" (by unfold Edge; cases k <;> cases h <;> decide)

/-- 各行分属各自的原方语境。必须保留各自方文所说的许可时，逐行判断，
    不让前一处同义词替换成为后一处的既定事实。 -/
def contexts (k h : Bool) := [
  hits "甘草" "炙甘草" (if k then half else half.erase "甘草"),
  hits "甘草" "甘草" jujube,
  hits "甘草節" "甘草節" jade,
  hits "甘草" "甘草" firm,
  hits "甘草" "甘草" amber,
  if h then hits "甘草" "甘草" ("甘草" :: jujube) else []]

def HasPair (s : List (String × String)) (a b : String) := (a,b) ∈ s

theorem actual_iff (k h : Bool) (L R : String → Prop) :
    (∃ p, Admits (fun i => i ∈ contexts k h) HasPair L R p) ↔ Compatible (Edge k h) L R := by
  have eq : Obstacle (fun i => i ∈ contexts k h) HasPair = Edge k h := by
    funext a b
    simp only [Obstacle,contexts,HasPair,Edge,pairs,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false]
    apply propext
    constructor
    · rintro ⟨i,(rfl|rfl|rfl|rfl|rfl|rfl),hi⟩ <;> grind
    · rintro (((((v|v)|v)|v)|v)|v) <;> exact ⟨_,by first | exact .inl rfl | grind,v⟩
  rw [joint_iff,eq]

/-- 若改试带例外的规则，数学上至少要豁免所有相碰的处方情境。
    例外有无史料支撑另查，不能倒推其真实存在。 -/
theorem exceptions_iff {I A B : Type} (must exceptions : I → Prop)
    (pair : I → A → B → Prop) (L : A → Prop) (R : B → Prop) :
    (∃ p, Admits must (fun i a b => pair i a b ∧ ¬exceptions i) L R p) ↔
    Within (fun i => must i ∧ ∃ a b, pair i a b ∧ L a ∧ R b) exceptions := by
  rw [joint_iff]
  constructor
  · rintro ok i ⟨m,a,b,t,x,y⟩
    exact Classical.byContradiction (fun n => ok a b x y ⟨i,m,t,n⟩)
  · exact fun e a b x y ⟨i,m,t,n⟩ => n (e i ⟨m,a,b,t,x,y⟩)

/-- 唐代两处甘遂半夏汤，一个不注甘草炙法，一个明言炙。
    东垣另方只在选择方后“或加”并与原方合用时计入。 -/
def sunHalf := ["甘遂","半夏","芍藥","甘草"]
def wangHalf := ["甘遂","半夏","芍藥","甘草"]
def li := ["黃芩","草龍膽","栝蔞根","黃柏","酒知母","桔梗","昆布","柴胡","炙甘草",
  "京三稜","廣朮","連翹","葛根","白芍藥","當歸梢","黃連","升麻"]

def more (add : Bool) :=
  hits "甘草" "甘草" sunHalf ++ hits "甘草" "炙甘草" wangHalf ++
  hits "炙甘草" "炙甘草" (if add then "海藻" :: li else li)

theorem more_pairs (add : Bool) :
    more add = [("甘草","甘遂"),("炙甘草","甘遂")] ++
      (if add then [("炙甘草","海藻")] else []) := by
  cases add <;> decide

def Expanded (k h add : Bool) (a b : String) :=
  Edge k h a b ∨ (a,b) ∈ more add

/-- 在也采用唐代两处方文的条件下，改读《金匮》一本作无不再改变配伍限制。
    这不证明异文无意义，仅说明另有独立于该项开关的推理路径。 -/
theorem unaffected (h add : Bool) : Expanded true h add = Expanded false h add := by
  funext a b
  cases h <;> cases add <;> simp [Expanded,Edge,cooccurrences,more_pairs] <;> grind

/-- 用同一组对应比较外推前后的全部损失。 -/
theorem extra_limits (k h add : Bool) (L R : String → Prop) :
    Compatible (Expanded k h add) L R ↔
    Compatible (Edge k h) L R ∧ ¬(L "甘草" ∧ R "甘遂") ∧
      ¬(L "炙甘草" ∧ R "甘遂") ∧ ¬(add ∧ L "炙甘草" ∧ R "海藻") := by
  unfold Compatible Expanded
  rw [more_pairs]
  cases add <;> simp only [Bool.false_eq_true,if_false,if_true,List.append_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] <;> grind

/-- 加入“或加海藻”可以严格缩小可行范围。只保留炙甘草和海藻两处对应，
    在所有《金匮》、胡洽读法下都有同一对照。 -/
theorem optional_separates (k h : Bool) :
    Compatible (Expanded k h false) (· = "炙甘草") (· = "海藻") ∧
    ¬Compatible (Expanded k h true) (· = "炙甘草") (· = "海藻") := by
  rw [extra_limits,extra_limits]
  cases k <;> cases h <;> simp [Compatible,Edge,cooccurrences]

/-- 十枣汤。已对齐同一次干预，且两项方后语都按正向读。
    post 是《千金》痰饮第六所指的下后，covers 为禁与的范围及于这次决定。 -/
def Tomorrow (down persists little narrow post covers q : Prop) :=
  (X20.nextSong down (persists ∧ (narrow → little)) → q) ∧
  (X20.nextJin down → q) ∧ (post → covers → ¬q)

theorem tomorrow_answers (down persists little narrow post covers : Prop) :
    (Tomorrow down persists little narrow post covers True ↔ ¬(post ∧ covers)) ∧
    (Tomorrow down persists little narrow post covers False ↔
      down ∧ ¬(persists ∧ (narrow → little))) := by
  simp only [Tomorrow,X20.nextSong,X20.nextJin]
  grind

theorem tomorrow_domain (d p l n prior scope : Prop) :
    (∃ q, Tomorrow d p l n prior scope q) ↔
    ¬(prior ∧ scope ∧ (¬d ∨ (d ∧ p ∧ (n → l)))) := by
  constructor
  · rintro ⟨q,h⟩
    simp only [Tomorrow,X20.nextSong,X20.nextJin] at h
    grind
  · intro ok
    exact ⟨¬d ∨ (d ∧ p ∧ (n → l)),by unfold Tomorrow X20.nextSong X20.nextJin; grind⟩

/-- 同指本次“下”时所有读法都被阻断的恰是已下、量少、病仍在且禁令及于次日。
    对每一读法还可另给最强输入域。 -/
theorem both_readings (d p l scope : Prop) :
    (∀ n, ¬∃ q, Tomorrow d p l n d scope q) ↔ d ∧ p ∧ l ∧ scope := by
  simp only [tomorrow_domain]
  constructor
  · intro h
    specialize h True
    grind
  · intro h n
    grind

/-- 分开两次下法。保留本次已下、量少、病仍在，
    若《千金》问此前另一次下法，且已知此前未下，则原冲突消失。
    同时，若本次未下而此前确曾下，且禁令仍管本次，反倒另有冲突。 -/
theorem prior_matters (n : Prop) :
    Tomorrow True True True n False True True ∧
    (¬∃ q, Tomorrow True True True n True True q) ∧
    (¬∃ q, Tomorrow False False False n True True q) ∧
    Tomorrow True True True n True False True ∧
    Tomorrow True False False n True True False := by
  simp [Tomorrow,X20.nextSong,X20.nextJin]

end MedicalHarness.Unified.Materia
