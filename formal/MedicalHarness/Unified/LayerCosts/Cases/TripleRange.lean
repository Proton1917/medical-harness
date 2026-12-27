import MedicalHarness.Unified.LayerCosts.Cases.Triple

/-! 三路与旧收费的重合上限。甲、丙只比较直接读强项的步骤，
    乙、丙另检验首次给 34667 前可能出现的步骤。 -/
namespace MedicalHarness.Unified.LayerCosts.Triple.Bound
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite Link

def targets : Terms := [34667,35713]
def before (v : Terms) : Terms := v.filter (· != 34667)
def strongArm (v allowed : Terms) (heads : List (Option Int)) : Arm :=
  ⟨v,allowed,heads,[],[],[(d,targets)]⟩
def forA := strongArm ma ma [some 16562,some 35863,none]
def forC := strongArm mc mc [some 34667,some 35713,none]
def forBC : Arm := ⟨mb,before mb,[some 34667],[],[],[]⟩
def forBZ := strongArm mb (before mb) [none]
def forCZ := strongArm mc (before mc) [none]

/-- 丙中的 24985 与 53688 还须逐项排除。其余位置只需检查前件和后件。 -/
def lanes : List (Arm × List Nat) :=
  [(forA,[38432,25933]),(forC,[25168,25169,25170,24985,53688]),
   (forBC,[25168]),(forBZ,[38432,25169]),(forCZ,[25169,25170])]

/-- 第一份覆盖总顶等背景且缺 35713。第二份反证 27331 在三路启动。
    第三份用于 24985 的补回点和 53688 的撤项点，缺 34667。 -/
def first : Terms := [-36156,-33834,-33833,-24082,-2971,-2436,721,2437,2438,2503,3530,5316,6434,6917,6933,7507,16562,17067,17898,23872,26891,27664,28660,31900,33774,33825,33826,33827,33828,33829,33830,33831,33832,33836,33837,33854,33966,34667,34810,34927,34973,35028,35114,35215,35219,35220,35221,35505,35523,35524,35600,35651,35745,35971,35979,36032,36062,36130,36132,36133,36155,36175,36206,36207,36475,36476,36486,36488,36489,36490,36492,36518,36519,36523,36524,36526,36612,36629,37001,37738,37739,38031,38032,38033,38034,38162,38278,38285,38318,38389,38416,38417,38418,38419,38489,38492,38493,38494,38497,38498,38503,38504,38619,38622,38719,38720,38721,38722,38743,38808,38857,38868,39199,39200,39483,39484,40295,40306,40307,40696,43505,43506,51399,53140,53420,54772,54773,54777,56727,56795,56796,56797,56800,56802,58183,58215,58217]
def second : Terms := [1469,2503,3289,16562,26891,33716,33785,34667,35713,35863]
def third : Terms := [-38446,-35099,2503,3515,6807,16562,26891,33957,35648,35713]
def witnesses : List Terms := [first,second,third]

private def separatePart (a : Arm) : Bool :=
  Private20.far a.model && check witnesses a plate &&
    Seven.blocks.all (fun b => b.all (check witnesses a)) &&
    (List.finRange 10).all (fun i => check witnesses a (Eleven.row i).arm) &&
    Eleven.crossArms.all (check witnesses a)

private def againstOld (i : Nat) : Bool :=
  lanes.all fun p => !(plausible (M409.row i) p.1) || p.2.contains i

set_option maxHeartbeats 8000000 in
private theorem ok : witnesses.all fast = true := by decide +kernel

theorem sound : ∀ v ∈ witnesses, source (val v) := fast_all ok

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem scan : M409.ids.all againstOld = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem sides : lanes.all (fun p => separatePart p.1) = true := by decide +kernel

variable {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}
  {m : M409.Assignment rs} {take : List Arm → Rule B} {t peer : Rule B}

def Prior (rs : List (Rule B)) (m : M409.Assignment rs) (take : List Arm → Rule B)
    (peer t : Rule B) :=
  Existing rs m take t ∨ Added rs peer t ∨ Cross rs t

/-- 对同一个已有分配和七组实际选择检查全部先前位置。
    处在当前范围的旧律只能取自对应编号列，未把范围相交视为实际重用。 -/
theorem restrict (e : Exact rs source Replay.consistent hidden)
    (pair : Selects rs m take) {a : Arm} {keys : List Nat} (mem : (a,keys) ∈ lanes)
    (pay : Pays source rs a.range t) (old : Prior rs m take peer t) :
    ∃ i ∈ keys, t = m.pick i := by
  have test : separatePart a = true := List.all_eq_true.mp sides _ mem
  simp only [separatePart,Bool.and_eq_true,List.all_eq_true] at test
  obtain ⟨⟨⟨⟨far,roof⟩,seven⟩,rows⟩,cross⟩ := test
  have out {u : Arm} (h : check witnesses a u) (charge : Pays source rs u.range t) : False :=
    Scope.separate e (check_ok sound h) pay charge rfl
  rcases old with (h|h|h|h|h)|⟨i,p,_⟩|⟨u,hu,p⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have use := overlap_possible e (m.paid i hi) pay
    have k : (!(plausible (M409.row i) a) || keys.contains i) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp scan i hi) _ mem
    exact ⟨i,by simpa [use] using k,rfl⟩
  · exact (out roof (plate_paid e pay.mem h.on)).elim
  · exact (out roof (plate_paid e pay.mem h.global_on)).elim
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨u,hu,p⟩ := (pair.2 b hb).2
    exact (out (seven b hb u hu) p).elim
  · exact (h.exclude_range pay (Private20.far_ok far)).elim
  · exact (out (rows i (List.mem_finRange i)) p).elim
  · exact (out (cross u hu) p).elim

end MedicalHarness.Unified.LayerCosts.Triple.Bound

/-! 在同一套分配里给出三路反证可用的旧位置。
    丙的两个特殊反模型分别处理补回和撤去，拒绝点不假定有合法扩充。 -/
namespace MedicalHarness.Unified.LayerCosts.Triple
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite Link
open Bound

variable {B : Type} {rs kept : List (Rule B)} {hidden : Val B → Prop}
  {m : M409.Assignment rs} {take : List Arm → Rule B} {peer t : Rule B}
  {xs ys : Terms} {outs : List (Option Int)}

private theorem charge (e : Exact rs source Replay.consistent hidden)
    (ok : source (val xs)) (on : On rs xs t) (read : vis t (val ys))
    {z : Int ⊕ B} (strong : S rs hidden z)
    (used : z ∈ t.needs ∨ t.gives = some z)
    (out : ∃ u, t.gives = some u ∧ kind u ∈ outs) :
    Pays source rs (strongArm xs ys outs).range t := by
  obtain ⟨u,g,k⟩ := out
  refine ⟨on.1,ok,on.2,read,⟨u,g,k,by simp [Arm.range,strongArm]⟩,
    by simp [Arm.range,strongArm],?_⟩
  intro p hp v hv base fire i hi
  obtain rfl := List.mem_singleton.mp hp
  have both := force_step e on.1 strong used hv (show contains v d from base) fire
  change i ∈ targets at hi
  rcases List.mem_cons.mp hi with rfl|h
  · exact both.1
  obtain rfl := List.mem_singleton.mp h
  exact both.2

private theorem lift {plain : List (Option Int)}
    (shown : (⟨xs,xs,plain,[],[],[]⟩ : Arm) ∈ arms) (hid : hiddenArm xs ∈ arms)
    (le : ∀ i, some i ∈ outs → some i ∈ plain)
    (pay : Pays source rs (strongArm xs ys outs).range t) :
    ∃ a ∈ arms, Pays source rs a.range t := by
  obtain ⟨z,g,tag,_⟩ := pay.output
  cases z with
  | inl i =>
    refine ⟨_,shown,pay.mem,pay.valid,pay.on,(body.mp pay.on).1,⟨_,g,le i tag,?_⟩,?_,?_⟩ <;>
      simp [Arm.range]
  | inr i =>
    refine ⟨_,hid,pay.mem,pay.valid,pay.on,(body.mp pay.on).1,
      ⟨_,g,.head _,by simp [hiddenArm,Arm.range]⟩,by simp [hiddenArm,Arm.range],pay.entails⟩

private theorem reading (e : Exact rs source Replay.consistent hidden)
    (ok : source (val xs)) (on : On rs xs t) (read : Reads rs hidden t)
    {h k : Int} (out : Strong.goal h k t) :
    Pays source rs (strongArm xs xs [some h,some k,none]).range t := by
  obtain ⟨z,hz,strong⟩ := read
  apply charge e ok on (body.mp on.2).1 strong (.inl hz)
  rcases out with g|g|⟨i,g⟩
  · exact ⟨_,g,.head _⟩
  · exact ⟨_,g,.tail _ (.head _)⟩
  · exact ⟨_,g,.tail _ (.tail _ (.head _))⟩

private theorem earlier (on : On rs xs t) (miss : Sum.inl 34667 ∉ t.needs) :
    vis t (val (before xs)) := by
  intro i hi
  exact List.mem_filter.mpr ⟨(body.mp on.2).1 i hi,
    by simpa using (show i ≠ 34667 from fun h => miss (h ▸ hi))⟩

private theorem prior_hidden (e : Exact rs source Replay.consistent hidden)
    (ok : source (val xs)) (on : On rs xs t)
    (miss : Sum.inl 34667 ∉ t.needs) {z : B}
    (g : t.gives = some (.inr z)) (s : S rs hidden (.inr z)) :
    Pays source rs (strongArm xs (before xs) [none]).range t :=
  charge e ok on (earlier on miss) s (.inr g) ⟨_,g,.head _⟩

private theorem prior_visible (on : On rs mb t)
    (miss : Sum.inl 34667 ∉ t.needs) (g : t.gives = some (.inl 34667)) :
    Pays source rs forBC.range t ∧ Pays source rs showB.range t := by
  exact ⟨⟨on.1,modelB,on.2,earlier on miss,⟨_,g,.head _,by simp [Arm.range,forBC]⟩,
      by simp [Arm.range,forBC],by simp [Arm.range,forBC]⟩,
    ⟨on.1,modelB,on.2,(body.mp on.2).1,
      ⟨_,g,.tail _ (.tail _ (.head _)),by simp [Arm.range,showB]⟩,
      by simp [Arm.range,showB],by simp [Arm.range,showB]⟩⟩

/-- 第三反模型含整个补回点 24985，也含拒绝点 53688 撤去 34667 后的全部前件。
    正因它仍缺 34667，在其最小隐扩充中为真的文字都不是强项。 -/
private theorem weak_third (e : Exact rs source Replay.consistent hidden)
    {z : Int ⊕ B} (on : ext rs (val third) z) (s : S rs hidden z) : False := by
  have good := sound third (by simp [witnesses])
  obtain ⟨_,w,leg,model⟩ := (e.iff _).mp good
  have bg : contains (val third) d := by simp [contains,val,d,third]
  have both := s _ _ good bg (e.down _ _ leg (h_sound model)) (e.model good) on
  exact (by decide : (34667:Int) ∉ third) both.1

private theorem from_subset {u v : Terms} (le : subset u v) : sub (val u) (val v) := by
  simpa [subset,sub,val] using le

private theorem not_24985 (e : Exact rs source Replay.consistent hidden)
    (m : M409.Assignment rs) : ¬Reads rs hidden (m.pick 24985) := by
  rintro ⟨z,hz,s⟩
  have paid := m.paid 24985 (by decide +kernel)
  have ins : (M409.row 24985).probe.insert = some 35713 := by rfl
  have le : sub (put (M409.row 24985).probe.point 35713) (val third) := by
    rintro i (hi|rfl)
    · exact from_subset (by decide +kernel : subset (M409.row 24985).w third) _ hi
    · exact (by decide : (35713:Int) ∈ third)
  apply weak_third e _ s
  cases z with
  | inl i => exact le i (.inl (paid.pays.1.1 i hz))
  | inr i => exact h_mono rs le i (paid.pays.2 _ ins i hz)

private theorem not_53688 (e : Exact rs source Replay.consistent hidden)
    (m : M409.Assignment rs) : ¬Reads rs hidden (m.pick 53688) := by
  rintro ⟨z,hz,s⟩
  have paid := m.paid 53688 (by decide +kernel)
  cases z with
  | inl i =>
    have incl : ∀ i ∈ (M409.row 53688).w, i = 34667 ∨ i ∈ third := by decide +kernel
    rcases incl i (paid.pays.1.1 i hz) with rfl|inside
    · exact weak34667 e s
    · exact weak_third (z := .inl i) e inside s
  | inr i =>
    have le := from_subset (by decide +kernel : subset (M409.row 53688).off third)
    exact weak_third (z := .inr i) e (h_mono rs le i (paid.off_on (by decide +kernel) i hz)) s

/-- 若六种范围都没有新律，五种实际用途便只能借用相应的旧位置。
    这里所有位置都指向同一个 409 试验分配。 -/
theorem cover (e : Exact rs source Replay.consistent hidden)
    (pair : Selects rs m take)
    (all : ∀ t ∈ kept, Bound.Prior rs m take peer t)
    (none : ∀ t, ∀ a ∈ arms, Pays source rs a.range t → t ∈ kept) :
    Cover rs hidden m := by
  have prior {t : Rule B} (h : ∃ a ∈ arms, Pays source rs a.range t) : Prior rs m take peer t := by
    obtain ⟨a,ha,pay⟩ := h
    exact all t (none t a ha pay)
  constructor
  · intro t on read out
    have pay : Pays source rs forA.range t := reading e modelA on read out
    have old := prior (lift (plain := showA.gives) (.head _) (.tail _ (.head _))
      (by simp [showA]) pay)
    obtain ⟨i,hi,rfl⟩ := Bound.restrict e pair (a := forA) (keys := [38432,25933])
      (.head _) pay old
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> simp
  · intro t on read out
    have pay : Pays source rs forC.range t := reading e modelC on read out
    have old := prior (lift (plain := showC.gives)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (by simp [showC]) pay)
    obtain ⟨i,hi,rfl⟩ := Bound.restrict e pair (a := forC) (keys := [25168,25169,25170,24985,53688])
      (.tail _ (.head _)) pay old
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact (not_24985 e m read).elim
    · exact (not_53688 e m read).elim
  · intro t on g miss
    obtain ⟨pay,shown⟩ := prior_visible on miss g
    have old := prior ⟨showB,.tail _ (.tail _ (.head _)),shown⟩
    obtain ⟨i,hi,eq⟩ := Bound.restrict e pair (a := forBC) (keys := [25168])
      (.tail _ (.tail _ (.head _))) pay old
    exact List.mem_singleton.mp hi ▸ eq
  · intro t on miss z g strong
    have pay : Pays source rs forBZ.range t := prior_hidden e modelB on miss g strong
    have old := prior (lift (plain := showB.gives) (.tail _ (.tail _ (.head _)))
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) pay)
    obtain ⟨i,hi,eq⟩ := Bound.restrict e pair (a := forBZ) (keys := [38432,25169])
      (.tail _ (.tail _ (.tail _ (.head _)))) pay old
    rcases List.mem_cons.mp hi with rfl|h
    · exact .inl eq
    · exact .inr (List.mem_singleton.mp h ▸ eq)
  · intro t on miss z g strong
    have pay : Pays source rs forCZ.range t := prior_hidden e modelC on miss g strong
    have old := prior (lift (plain := showC.gives)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (by simp) pay)
    obtain ⟨i,hi,eq⟩ := Bound.restrict e pair (a := forCZ) (keys := [25169,25170])
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) pay old
    rcases List.mem_cons.mp hi with rfl|h
    · exact .inl eq
    · exact .inr (List.mem_singleton.mp h ▸ eq)

end MedicalHarness.Unified.LayerCosts.Triple

/-! 实表上把三路的旧位置审查和重放矛盾连接起来。只使用同一候选中的律。 -/
namespace MedicalHarness.Unified.LayerCosts.Triple
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite Link

variable {B : Type} {rs kept : List (Rule B)} {hidden : Val B → Prop}
    {m : M409.Assignment rs} {take : List Arm → Rule B} {peer : Rule B}

/-- 保留名单可含 409 点、面板与独占入口、已选双列、九条双结论和共同入口。
    另给出一条未被它们使用的实际律及其六种范围之一。 -/
theorem gain (e : Exact rs source Replay.consistent hidden) (pair : Selects rs m take)
    (all : ∀ t ∈ kept, Bound.Prior rs m take peer t) :
    ∃ t ∈ rs, t ∉ kept ∧ ∃ a ∈ arms, Pays source rs a.range t :=
  outside e m kept (cover e pair all)

end MedicalHarness.Unified.LayerCosts.Triple

/-! 三路与五组的交叉排除。第三组加入背景时还要补入 2445、2503 的后果 28660。
    第二组从反向排除，背景加乙或丙模型后仍可缺 35114。 -/
namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite SupportPath

private def trial (a : Arm) : List Terms :=
  [28660 :: Triple.d ++ a.model, Replay27070.d ++ Triple.mb,
    Replay27070.d ++ Triple.mc].filter fast

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem separate_triple :
    configs.all (fun q => q.1.all fun a => Triple.arms.all (check (trial a) a)) = true :=
  by decide +kernel

variable {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}

theorem three_tracks (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (gate peer : Rule B) {t : Rule B}
    (pay : ∃ a ∈ Triple.arms, Scope.Pays source rs a.range t) :
    Tracks rs [t] (label m gate peer) := by
  obtain ⟨b,hb,use⟩ := pay
  intro cfg hc j r hr s hs p
  obtain rfl := List.mem_singleton.mp hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hs)
  have test := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp separate_triple cfg hc) a ha) b hb
  have ok : ∀ v ∈ trial a, source (val v) :=
    fun _ hv => fast_ok (List.mem_filter.mp hv).2
  exact (Scope.separate e (check_ok ok test) p use rfl).elim

end MedicalHarness.Unified.LayerCosts.Link
