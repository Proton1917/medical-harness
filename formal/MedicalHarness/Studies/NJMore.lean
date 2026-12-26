import MedicalHarness.Studies.NJ14
import MedicalHarness.Studies.NJ42
import MedicalHarness.Studies.NJ53
import MedicalHarness.Studies.NJ75

namespace MedicalHarness.Studies.NJMore
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.NJCore

/-! 十四难。“反此”可试取五层倒序。较弱的读法只固定行向及两端，
不要求第几至和第几损是同一计量。 -/
def layers := ((NJ14.loss.take 5).map Prod.snd)
def upperEnd := ["皮毛","皮聚毛落"]
def lowerEnd := ["骨","骨痿不能起"]
def WeakOrder (xs : List Terms) :=
  xs.Perm layers ∧ xs.head? = some lowerEnd ∧ xs.getLast? = some upperEnd
def rearranged := [lowerEnd, ["血脉","虚少不能荣"], ["肌肉","消瘦饮食不为肌肤"],
  ["筋","缓不能自持"], upperEnd]

theorem reverseOk : WeakOrder layers.reverse :=
  ⟨List.reverse_perm _,rfl,rfl⟩

theorem endpointOk : WeakOrder rearranged := by
  refine ⟨?_,rfl,rfl⟩
  decide

theorem middleOpen :
    ∃ a b, WeakOrder a ∧ WeakOrder b ∧ a = layers.reverse ∧ b ≠ layers.reverse ∧ a[1]? ≠ b[1]? :=
  ⟨_,_,reverseOk,endpointOk,rfl,by decide,by decide⟩

def terminal (direction : String) (xs : List Terms) :=
  applyTable NJ14.loss (direction :: xs.getLast?.getD [])
theorem endSigns :
    terminal "从上下" layers = ["死"] ∧ terminal "从下上" layers.reverse = ["死"] ∧
    terminal "从下上" rearranged = ["死"] ∧ terminal "从下上" layers = [] := by decide

def orders := Json.array ([layers,layers.reverse,rearranged].map fun xs =>
  .obj [("次序",.array (xs.map Json.strings)),("从上下的终候",.strings (terminal "从上下" xs)),
    ("从下上的终候",.strings (terminal "从下上" xs))])

/-- “不为”与“不能为”先按事实与能力两层试读。只有实际成就才要求有能力。 -/
def Can (happens possible : Prop) := happens → possible
theorem abilityModels : Can False True ∧ Can False False := ⟨fun _ => trivial,id⟩
theorem inability {h p : Prop} (bridge : Can h p) (n : ¬p) : ¬h := fun x => n (bridge x)
theorem notConverse : ¬∀ h p, Can h p → ¬h → ¬p :=
  fun f => f False True abilityModels.1 id trivial

def counts : Table := [
  (["再呼一至","再吸一至","分段计"],["两段各一至"]),
  (["再呼再吸","合计方一至","依底本断句"],["无魂","当死"]),
  (["再呼再吸","合计方一至","依底本断句","能行"],["行尸"]),
  (["一呼一至","一吸一至","能行"],["损","犹当着床"]),
  (["上部有脉","下部无脉"],["当吐"]),
  (["上部有脉","下部无脉","不吐"],["死"]),
  (["上部无脉","下部有脉"],["虽困无害","脉有根本","不死"])]
theorem disjointCounts (exhale inhale total : Nat) (e : exhale = 1) (i : inhale = 1)
    (separate : total = exhale + inhale) : total ≠ 1 := by omega
theorem distinctCounts :
    applyTable counts ["再呼一至","再吸一至","分段计"] = ["两段各一至"] ∧
    applyTable counts ["再呼再吸","合计方一至","依底本断句","能行"] = ["无魂","当死","行尸"] ∧
    applyTable counts ["一呼一至","一吸一至","能行"] = ["损","犹当着床"] := by decide
theorem noSilence :
    applyTable counts ["上部有脉"] = [] ∧
    applyTable counts ["上部有脉","下部无脉"] = ["当吐"] ∧
    applyTable counts ["上部有脉","下部无脉","不吐"] = ["当吐","死"] ∧
    applyTable counts ["上部无脉","下部有脉"] = ["虽困无害","脉有根本","不死"] := by decide

/-! 十五难。四时命名、按脉取象和胃气分级是三组材料。 -/
def imagery : Table := [
  (["春","万物始生","未有枝叶"],["濡弱而长","弦"]),
  (["夏","万物盛","垂枝布叶下曲"],["来疾去迟","钩"]),
  (["夏","万物茂","垂枝布叶下曲"],["来疾去迟","钩"]),
  (["秋","华叶皆落","枝独在若毫毛"],["轻虚以浮","毛"]),
  (["冬","万物藏","水凝如石"],["沉濡而滑","石"])]

theorem seasonNames :
    (imagery.all fun r => r.2.all fun y =>
      (applyTable NJ14.seasons (r.1.take 1)).contains y) = true ∧
    applyTable imagery ["夏","万物盛","垂枝布叶下曲"] =
      applyTable imagery ["夏","万物茂","垂枝布叶下曲"] ∧
    applyTable imagery ["夏","万物盛"] = [] := by decide

def portraits : Table := [
  (["春","厌厌聂聂","如循榆叶"],["平"]),
  (["春","益实而滑","如循长竿"],["病"]),
  (["春","急而劲益强","如新张弓弦"],["死"]),
  (["夏","累累如环","如循琅玕"],["平"]),
  (["夏","来而益数","如鸡举足"],["病"]),
  (["夏","前曲后居","如操带钩"],["死"]),
  (["秋","蔼蔼如车盖","按之益大"],["平"]),
  (["秋","不上不下","如循鸡羽"],["病"]),
  (["秋","按之萧索","如风吹毛"],["死"]),
  (["冬","上大下兑","濡滑如雀之喙"],["平"]),
  (["冬","啄啄连属","其中微曲"],["病"]),
  (["冬","来如解索","去如弹石"],["死"])]

def checkPortrait (r : Rule) :=
  applyTable portraits r.1 == r.2 &&
  r.1.all (fun x => applyTable portraits (r.1.erase x) == []) &&
  applyTable NJ14.grading r.1 == []

theorem allPortraits : portraits.length = 12 ∧ portraits.all checkPortrait = true ∧
    portraits.map Prod.snd = NJ14.grading.map Prod.snd ∧
    portraits.map (fun r => r.1.head?) = NJ14.grading.map (fun r => r.1.head?) := by decide

theorem noExchange :
    applyTable portraits ["冬","上大下兑","濡滑如雀之喙"] = ["平"] ∧
    applyTable NJ14.grading ["冬","上大下兑","濡滑如雀之喙"] = [] ∧
    applyTable NJ14.grading ["冬","石","微见"] = ["平"] ∧
    applyTable portraits ["冬","石","微见"] = [] := by decide

/-- “衰乃见”先按见则衰读。两个譬喻试合读、分读。 -/
def spleenSigns : Table := [
  (["胃"],["水谷之海","主禀"]),
  (["四时"],["皆以胃气为本"]),
  (["脾平和"],["不可得见"]),
  (["脾脉见"],["脾衰"]),
  (["脾脉","如雀之啄","如水之下漏","合读"],["脾衰见"]),
  (["脾脉","如雀之啄","分读"],["脾衰见"]),
  (["脾脉","如水之下漏","分读"],["脾衰见"])]

theorem bird :
    applyTable spleenSigns ["脾脉","如雀之啄","合读"] = [] ∧
    applyTable spleenSigns ["脾脉","如雀之啄","分读"] = ["脾衰见"] ∧
    applyTable spleenSigns ["脾脉","如雀之啄","如水之下漏","合读"] = ["脾衰见"] ∧
    applyTable spleenSigns ["脾脉","濡滑如雀之喙","分读"] = [] ∧
    applyTable portraits ["冬","啄啄连属","其中微曲"] = ["病"] ∧
    applyTable portraits ["冬","如雀之啄","如水之下漏"] = [] := by decide

def Visible (well weak seen : Prop) := (well → ¬seen) ∧ (seen → weak)
theorem weakSight :
    Visible False True True ∧ Visible False True False ∧ Visible True False False :=
  ⟨⟨fun h => h.elim,id⟩,⟨fun _ => id,fun _ => trivial⟩,⟨fun _ => id,id⟩⟩
theorem invisible (w d v : Prop) (h : Visible w d v) (sound : ¬d) : ¬v :=
  fun x => sound (h.2 x)

/-! 四十二难。后段的“三合三合之大半”逐字保留。检验分数所辖的量，
不假定重字必为衍文。沿用容量每合二十四格。 -/
def rearWater (whole base fraction : Nat) := (60 + whole)*24 + base*fraction
def grain := 240*24
def sample (k : Nat) := rearWater 3 3 k
def single (k : Nat) := rearWater 3 1 k
def attached (k : Nat) := rearWater 0 3 k

theorem corresponding (k : Nat) : (NJ42.capacities k)[1]? = some (grain + single k) := by
  unfold NJ42.capacities grain single rearWater
  simp
  omega
theorem scaling (k : Nat) :
    sample k = single k + 2*k ∧ sample k = attached k + 3*24 := by
  unfold sample single attached rearWater
  omega
theorem sameBase (k : Nat) : sample k = single k ↔ k = 0 := by
  have := (scaling k).1
  omega
theorem waterCases :
    [sample 12,single 12,attached 12] = [1548,1524,1476] ∧
    [sample 16,single 16,attached 16] = [1560,1528,1488] ∧
    (NJ42.organs 10)[2]?.bind NJ42.Quantity.volumeInUnits = none := by decide

def waterData := Json.array ([12,16].map fun k => .obj [
  ("一合折格",.num 24),("大半折格",.num k),("谷格",.num grain),
  ("三合另加三合之大半所计水格",.num (sample k)),
  ("三合另加一合之大半所计水格",.num (single k)),
  ("三合作复指所计水格",.num (attached k)),
  ("各读法谷水合计格",.array ([sample k,single k,attached k].map fun w => .num (grain+w))),
  ("未择读法时原记录的总容量格",
    .optional .num ((NJ42.organs 10)[2]?.bind NJ42.Quantity.volumeInUnits))])

/-- 改用每分六格核直径，仅在本组长度中使用。 -/
def diameters (large : Nat) : List (String × Nat) := [
  ("小肠",8*6+2), ("回肠",60+20), ("回肠异文",60+30),
  ("大肠",60+20), ("大肠异文",60),
  ("广肠",120+large), ("广肠异文",120+30), ("肛门",120+large)]
def diam (d : Nat) (k : String) := (diameters d).lookup k
theorem diameterReadings :
    diam 30 "小肠" = some 50 ∧ diam 30 "回肠" = diam 30 "大肠" ∧
    diam 30 "回肠异文" ≠ diam 30 "大肠异文" ∧
    diam 30 "广肠" = diam 30 "广肠异文" ∧
    diam 40 "广肠" ≠ diam 40 "广肠异文" := by decide
theorem diameterChange (d : Nat) :
    (diam d "广肠" = diam d "广肠异文" ↔ d = 30) ∧
    diam d "广肠" = diam d "肛门" := by
  change (some (120+d) = some (120+30) ↔ d = 30) ∧ some (120+d) = some (120+d)
  simp
  omega

def diameterData := Json.array ([30,40].map fun d =>
  .obj [("每分格数",.num 6),("一寸之大半格数",.num d),("径",.array
    ((diameters d).map fun p => .obj [("部位或读法",.str p.1),("格数",.num p.2)]))])

def dimensions : Table := [
  (["小肠"],["长三丈二尺","广二寸半","左回叠积","十六曲"]),
  (["大肠"],["长二丈一尺","广四寸","当脐右回","十六曲"]),
  (["膀胱"],["纵广九寸","盛溺九升九合"]),
  (["胆"],["在肝之短叶间","盛精汁三合"]),
  (["心"],["七孔","三毛","盛精汁三合","主藏神"]),
  (["肝"],["左三叶","右四叶","主藏魂"]),
  (["脾"],["扁广三寸","长五寸","散膏半斤","裹血","温五脏","主藏意"]),
  (["肺"],["六叶","两耳","主藏魄"]),
  (["肾"],["两枚","主藏志"])]

theorem differentMeasures :
    "十六曲" ∈ applyTable dimensions ["小肠"] ∧
    "十六曲" ∈ applyTable dimensions ["大肠"] ∧
    "当脐右回" ∉ applyTable dimensions ["小肠"] ∧
    "左回叠积" ∉ applyTable dimensions ["大肠"] ∧
    "盛精汁三合" ∈ applyTable dimensions ["心"] ∧
    "盛精汁三合" ∈ applyTable dimensions ["胆"] ∧
    "主藏神" ∉ applyTable dimensions ["胆"] ∧
    applyTable dimensions ["十六曲"] = [] := by decide

/-! 五十三难。问辞的“七”字异读，和答辞明列的五条边分开。
一步指一次传递，起点暂不算一次传递。“伤”不自动等于到访。 -/
def itinerary (n : Nat) := NJ53.walk NJ53.overcomes "心" n
def named := ["心","肺","肝","脾","肾","心"]

theorem quotedPath :
    itinerary 5 = named ∧ named.length - 1 = 5 ∧
    itinerary 6 = named ++ ["肺"] ∧ itinerary 7 = named ++ ["肺","肝"] ∧
    (itinerary 7).take named.length = named := by decide

/-- 试按“次”只要求依所胜相次。示例必须全部保留，可以不再续推。 -/
def Continues (n : Nat) := (itinerary n).take named.length = named
theorem unspecifiedSteps :
    (∃ n, Continues n ∧ n = 7) ∧ (∃ n, Continues n ∧ n ≠ 7) :=
  ⟨⟨7,quotedPath.2.2.2.2,rfl⟩,⟨5,by unfold Continues; decide,by decide⟩⟩
theorem exhausted (n : Nat) (kept : n = named.length - 1) (seven : n = 7) : False := by
  rw [quotedPath.2.1] at kept
  omega

def arrivals (s : String) := (itinerary 5).count s
def Once (injury : String → Nat) := ∀ s ∈ named, 1 ≤ injury s ∧ injury s ≤ 1
theorem onceModel : Once (fun _ => 1) := fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩
theorem countsHeart :
    arrivals "心" = 2 ∧ (itinerary 5).tail.Nodup ∧ (itinerary 5).dropLast.Nodup := by decide
theorem secondInjury (injury : String → Nat) (one : Once injury)
    (everyVisit : injury "心" = arrivals "心") : False := by
  have h := (one "心" (by decide)).2
  rw [everyVisit, countsHeart.1] at h
  contradiction

def steps := Json.array ([5,6,7].map fun n =>
  .obj [("传递次数",.num n),("计入起点的项数",.num (itinerary n).length),
    ("按传所胜续行",.strings (itinerary n)),("心出现次数",.num ((itinerary n).count "心"))])

/-- 五十六难，季与天干分列。时日按条内记载，不将同一时令自动当成拒受。 -/
def times : List (String × String × String) := [
  ("脾","季夏","戊己"),("肺","秋","庚辛"),("肾","冬","壬癸"),
  ("肝","春","甲乙"),("心","夏","丙丁")]

def correctTime (r : Terms) : Bool :=
  times.any fun p => r[2]? == some p.1 && r[5]? == some (p.2.1 ++ p.2.2)

theorem allTimes : (times.map Prod.fst).Nodup ∧
    (times.map fun p => p.2.1).Nodup ∧
    NJ53.entries.all correctTime = true ∧
    correctTime ["肺","肝","脾","肥气","左胁下如覆杯","秋庚辛"] = false := by decide

def stasis (incoming ascendant refusesReturn intendsReturn : Prop) :=
  incoming ∧ ascendant ∧ intendsReturn ∧ refusesReturn
def Events (incoming welcomed tries back ascendant stuck : Prop) :=
  (ascendant → ¬welcomed) ∧ (incoming ∧ ¬welcomed ∧ tries ∧ ¬back → stuck)

theorem possibleStasis :
    Events True False True False True True ∧ Events True False True True True False :=
  ⟨⟨fun _ => id,fun _ => trivial⟩,⟨fun _ => id,fun h => h.2.2.2 trivial⟩⟩

theorem held {i w t b a s : Prop} (e : Events i w t b a s) (facts : stasis i a (¬b) t) : s :=
  e.2 ⟨facts.1,e.1 facts.2.1,facts.2.2.1,facts.2.2.2⟩

theorem notEnough :
    ¬∀ i w t b a s, Events i w t b a s → i → a → t → s :=
  fun f => f True False True True True False possibleStasis.2 trivial trivial trivial

def calendar := Json.array (times.map fun x =>
  .obj [("当传者",.str x.1), ("适王",.str x.2.1), ("日干",.str x.2.2)])

/-! 七十五难。一般的“当”、本例的“欲令”和实际成否分开。
木欲实与东方实之间的联系也须另行给出。 -/
structure BalanceCase where
  eastFull : Prop
  westEmpty : Prop
  woodTending : Prop
  metalOught : Prop
  drainFire : Prop
  assistWater : Prop
  aimToPrevent : Prop
  effective : Nat → Prop

def Norms (x : BalanceCase) :=
  (x.woodTending → x.metalOught) ∧
  (x.eastFull ∧ x.westEmpty → x.drainFire ∧ x.assistWater ∧ x.aimToPrevent)
def SameExample (x : BalanceCase) := x.eastFull ∧ x.westEmpty
def LinkWood (x : BalanceCase) := x.eastFull → x.woodTending
def OughtRealized (x : BalanceCase) (t : Nat) := x.metalOught → x.effective t
def AimRealized (x : BalanceCase) (t : Nat) := x.aimToPrevent → ¬x.effective t

def exampleWith (reality : Nat → Prop) : BalanceCase :=
  ⟨True,True,True,True,True,True,True,reality⟩

theorem flexible (r : Nat → Prop) :
    Norms (exampleWith r) ∧ SameExample (exampleWith r) ∧ LinkWood (exampleWith r) :=
  ⟨⟨id,fun _ => ⟨trivial,trivial,trivial⟩⟩,⟨trivial,trivial⟩,id⟩

theorem noLink :
    ∃ x, Norms x ∧ SameExample x ∧ ¬x.woodTending ∧ ¬x.metalOught ∧ x.aimToPrevent :=
  ⟨⟨True,True,False,False,True,True,True,fun _ => False⟩,
    ⟨id,fun _ => ⟨trivial,trivial,trivial⟩⟩,⟨trivial,trivial⟩,id,id,trivial⟩

theorem distinctRoles (x : BalanceCase) (r : Norms x) (e : SameExample x) (link : LinkWood x) :
    x.metalOught ∧ x.drainFire ∧ x.assistWater ∧ x.aimToPrevent :=
  ⟨r.1 (link e.1),r.2 e⟩

theorem twoRealities (t : Nat) :
    (∃ x, Norms x ∧ SameExample x ∧ LinkWood x ∧ x.effective t) ∧
    (∃ x, Norms x ∧ SameExample x ∧ LinkWood x ∧ ¬x.effective t) := by
  obtain ⟨r,e,l⟩ := flexible (fun _ => True)
  obtain ⟨p,q,s⟩ := flexible (fun _ => False)
  exact ⟨⟨_,r,e,l,trivial⟩,⟨_,p,q,s,id⟩⟩

theorem separateTimes {t s : Nat} (diff : t ≠ s) :
    ∃ x, Norms x ∧ SameExample x ∧ LinkWood x ∧ OughtRealized x t ∧ AimRealized x s := by
  obtain ⟨r,e,l⟩ := flexible (· = t)
  exact ⟨_,r,e,l,fun _ => rfl,fun _ => Ne.symm diff⟩

theorem simultaneous (x : BalanceCase) (t : Nat) (r : Norms x) (e : SameExample x)
    (link : LinkWood x) (duty : OughtRealized x t) (aim : AimRealized x t) : False := by
  obtain ⟨ought,_,_,purpose⟩ := distinctRoles x r e link
  exact aim purpose (duty ought)

def roles := tableData NJ75.balance [
  ["木欲实"],["东方实","西方虚"],["东方实","西方虚","木欲实"],["南火","北水"]]

def family : Table := [
  (["南火","火为木之子","子能令母实"], ["火能令木实"]),
  (["北水","水为木之母","母能令子虚"], ["水能令木虚"]),
  (["水胜火"],["水所胜为火"]),
  (["不能治其虚"],["经言何问其余"])]
theorem abilityOnly :
    applyTable family ["南火","火为木之子","子能令母实"] = ["火能令木实"] ∧
    applyTable family ["北水","水为木之母","母能令子虚"] = ["水能令木虚"] ∧
    applyTable family ["水胜火"] = ["水所胜为火"] ∧
    applyTable family ["泻南火","补北水"] = [] := by decide

/-- 只有补入“该能力实际发挥”才把能推到已。 -/
def BothCapacities (full weak : Prop) :=
  Can full ("火能令木实" ∈ applyTable family ["南火","火为木之子","子能令母实"]) ∧
  Can weak ("水能令木虚" ∈ applyTable family ["北水","水为木之母","母能令子虚"]) ∧ ¬(full ∧ weak)

theorem resolveFamily {x y : Prop} (h : BothCapacities x y)
    (fires : "火能令木实" ∈ applyTable family ["南火","火为木之子","子能令母实"] → x) :
    x ∧ ¬y := by
  have xh := fires (by decide)
  exact ⟨xh,fun yh => h.2.2 ⟨xh,yh⟩⟩
theorem differentEffects : BothCapacities True False ∧ BothCapacities False True ∧
    BothCapacities False False :=
  ⟨⟨fun _ => by decide,fun h => h.elim,fun h => h.2⟩,
   ⟨fun h => h.elim,fun _ => by decide,fun h => h.1⟩,
   ⟨fun h => h.elim,fun h => h.elim,fun h => h.1⟩⟩

/-! 十四难两处“困（或作死）”的读法彼此独立。保留原表，另试交叉取读。 -/
def separately (fast slow : Bool) (breaths beats : Nat) :=
  NJ14.grade breaths beats (if beats = 1 then slow else fast)

theorem twoVariants (fast slow : Bool) :
    separately fast slow 1 5 = some (if fast then "死" else "困") ∧
    separately fast slow 3 1 = some (if slow then "死" else "困") ∧
    separately fast slow 1 6 = some "命绝" ∧ separately fast slow 4 1 = some "命绝" ∧
    applyTable NJ14.paired ["各五至","不大不小"] = ["困","可治"] := by
  cases fast <;> cases slow <;> decide

theorem separateWitness :
    separately false true 1 5 ≠ separately false true 3 1 ∧
    separately true false 1 5 ≠ separately true false 3 1 := by decide

def variantData := Json.array ([false,true].flatMap fun fast =>
  [false,true].map fun slow =>
    .obj [("五至取异文",.flag fast),("三呼取异文",.flag slow),
      ("一呼五至",.optional .str (separately fast slow 1 5)),
      ("三呼一至",.optional .str (separately fast slow 3 1)),
      ("另问一呼一吸各五至且不大不小",.strings (applyTable NJ14.paired ["各五至","不大不小"]))])

def q68 : Quote := ⟨"NJ14", 68, "然，至之脈，一呼再至曰平，三至曰離經，四至曰奪精，五至曰困（或作「死」。），六至曰命絕，此至之脈也。何謂損？一呼一至曰離經，再呼一至曰奪精，三呼一至曰困（或作「死」。），四乎一至曰命絕，此謂（或無「謂」字。）損之脈也。至脈從下上，損脈從上下也。"⟩
def q69 : Quote := ⟨"NJ14", 69, "損脈之為病奈何？"⟩
def q70 : Quote := ⟨"NJ14", 70, "然，一損損於皮毛，皮聚而毛落；二損損於血脈，血脈虛少，不能榮於五藏六府也；三損損於肌肉，肌肉消瘦，飲食不（或作「不能」。）為肌膚；四損損於筋，筋緩不能自收持；五損損於骨，骨痿不能起於床。反此者，至脈之病也（或作「至於收病也」。）。從上下者，骨痿不能起於床者死；從下上者，皮聚而毛落者死。"⟩
def q73 : Quote := ⟨"NJ14", 73, "脈有一呼再至，一吸再至；有一呼三至，一吸三至；有一呼四至，一吸四至；有一呼五至，一吸五至；有一呼六至，一吸六至；有一呼一至，一吸一至；有再呼一至，再吸一至；有呼吸再，至（謂再呼再吸，脈方一至。據此斷句。）。脈來如此，何以別知其病也？"⟩
def q74 : Quote := ⟨"NJ14", 74, "然，脈來一呼再至，一吸再至，不大不小曰平。一呼三至，一吸三至，為適得病，前大後小，即頭痛、目眩；前小後大，即胸滿短氣。一呼四至，一吸四至，病欲甚，脈洪大者，苦煩滿；沉細者，腹中痛；滑者傷熱；濇者中霧露。一呼五至，一吸五至，其人當困，沉細夜加，浮大晝加，不大不小，雖困可治，其有大小者，為難治。一呼六至，一吸六至，為死脈也。沉細夜死，浮大晝死。"⟩
def q75 : Quote := ⟨"NJ14", 75, "一呼一至，一吸一至，名曰損，人雖能行，猶當著床。所以然者，血氣皆不足故也。再呼一至，再吸一至，呼吸再，至，名曰無魂，無魂者當死也，人雖能行，名曰行尸。"⟩
def q76 : Quote := ⟨"NJ14", 76, "上部有脈，下部無脈，其人當吐，不吐者死。上部無脈，下部有脈，雖困無能為害也。所以然者，譬如人之有尺，樹之有根，枝葉雖枯槁，根本將自生，脈有根本，人有元氣，故知不死。"⟩
def q79 : Quote := ⟨"NJ14", 79, "十五難曰：經言春脈弦，夏脈鉤，秋脈毛，冬脈石，是王脈耶？將病脈也？"⟩
def q80 : Quote := ⟨"NJ14", 80, "然，弦、鉤、毛、石者，四時之脈也。"⟩
def q81 : Quote := ⟨"NJ14", 81, "春脈弦者，肝東方木也，萬物始生，未有枝葉。故其脈之來，濡弱而長，故曰弦。"⟩
def q82 : Quote := ⟨"NJ14", 82, "夏脈鉤者，心南方火也，萬物之所盛（或作「茂」。），垂枝布葉，皆下曲如鉤。故其脈之來疾去遲，故曰鉤。"⟩
def q83 : Quote := ⟨"NJ14", 83, "秋脈毛者，肺西方金也，萬物之所終，草木華葉，皆秋而落，其枝獨在，若毫毛也。故其脈之來，輕虛以浮，故曰毛。"⟩
def q84 : Quote := ⟨"NJ14", 84, "冬脈石者，腎北方水也，萬物之所藏也，盛冬之時，水凝如石，故其脈之來，沉濡而滑，故曰石。"⟩
def q85 : Quote := ⟨"NJ14", 85, "此四時之脈也。"⟩
def q86 : Quote := ⟨"NJ14", 86, "如有變奈何？"⟩
def q87 : Quote := ⟨"NJ14", 87, "然，春脈弦，反者為病。"⟩
def q88 : Quote := ⟨"NJ14", 88, "何謂反？"⟩
def q89 : Quote := ⟨"NJ14", 89, "然，其氣來實強，是謂太過，病在外；氣來虛微，是謂不及，病在內。氣來厭厭聶聶，如循榆葉曰平；益實而滑，如循長竿曰病；急而勁益強，如新張弓弦曰死。春脈微弦曰平，弦多胃氣少曰病，但弦無胃氣曰死，春以胃氣為本。"⟩
def q90 : Quote := ⟨"NJ14", 90, "夏脈鉤，反者為病，何謂反？"⟩
def q91 : Quote := ⟨"NJ14", 91, "然，其氣來實強，是謂太過，病在外；氣來虛微，是謂不及，病在內。其脈來累累如環，如循琅玕，曰平，來而益數，如鷄舉足者曰病；前曲後居，如操帶鉤曰死。夏脈微鉤曰平，鉤多胃氣少曰病，但鉤無胃氣曰死，夏以胃氣為本。"⟩
def q92 : Quote := ⟨"NJ14", 92, "秋脈毛，反者為病，何謂反？"⟩
def q93 : Quote := ⟨"NJ14", 93, "然，其氣來實強，是謂太過，病在外；氣來虛微，是謂不及，病在內。其脈來藹藹如車蓋，按之益大曰平；不上不下，如循鷄羽曰病；按之蕭索，如風吹毛曰死。秋脈微毛曰平。毛多胃氣少曰病，但毛無胃氣曰死，秋以胃氣為本。"⟩
def q94 : Quote := ⟨"NJ14", 94, "冬脈石，反者為病，何謂反？"⟩
def q95 : Quote := ⟨"NJ14", 95, "然，其氣來實強，是謂太過，病在外；氣來虛微，是謂不及，病在內。脈來上大下兌，濡滑如雀之喙曰平，啄啄連屬，其中微曲曰病；來如解索，去如彈石曰死。冬脈微石曰平，石多胃氣少曰病，但石無胃氣曰死，冬以胃氣為本。"⟩
def q96 : Quote := ⟨"NJ14", 96, "胃者，水穀之海，主稟，四時（或無「故」字。）皆以胃氣為本，是謂四時之變，病、死、生之要會也。脾者，中州也，其平和不可得見，衰乃見耳。來如雀之啄，如水之下漏，是脾之衰見也。"⟩
def q248 : Quote := ⟨"NJ42", 248, "然，胃大一尺五寸，徑五寸，長二尺六寸，橫屈受水穀三斗五升，其中常留穀二斗，水一斗五升。小腸大二寸半，徑八分分之少半（中國迄今發現最早的數學文本《筭數書》，成書於西漢初，距今2193年，云：「少半乘少半，九分之一也；半步乘半步，四分之一也；半步乘少半步，六分之一也；少半乘大半，九分之二也。」。知「少半」為1/3，「大（太）半」為1/2。），長三丈二尺，受穀二斗四升，水六升三合合之太（或作「大」。）半。迴腸大四寸，徑一寸寸之少半（或作「徑一寸半」。），長二丈一尺，受穀一斗，水七升半。廣腸大八寸，徑二寸寸之大半（或作「二寸半」。），長二尺八寸，受穀九升三合八分合之一。故腸胃凡長五丈八尺四寸，合受水穀九斗二升一合合之大半（或作「八斗七升六合八分合之一」。），此腸胃長短，受水穀之數也。"⟩
def q249 : Quote := ⟨"NJ42", 249, "肝重四斤（或作「二斤」。）四兩，左三葉，右四葉，凡七葉，主藏魂。心重十二兩，中有七孔三毛，盛精汁三合，主藏神。脾重二斤三兩，扁廣三寸，長五寸，有散膏半斤，主裹血，溫五藏，主藏意。肺重三斤三兩，六葉兩耳，凡八葉，主藏魄。腎有兩枚，重一斤一兩，主藏志。"⟩
def q250 : Quote := ⟨"NJ42", 250, "膽在肝之短葉間，重三兩三銖，盛精汁三合。胃重二斤二兩，紆曲屈伸，長二尺六寸，大一尺五寸，徑五寸，盛穀二斗，水一斗五升。小腸重二斤十四兩，長三丈二尺，廣二寸半，徑八分分之少半，左迴疊積十六曲，盛穀二斗四升，水六升三合三合之大半。大腸重二斤十二兩，長二丈一尺，廣四寸，徑一寸寸之少半（或作「徑一寸」。），當齊右迴十六曲，盛穀一斗，水七升半。膀胱重九兩二銖，縱廣九寸，盛溺九升九合。"⟩
def q251 : Quote := ⟨"NJ42", 251, "口廣二寸半，唇至齒長九分，齒以後至會厭深三寸半，大容五合。舌重十兩，長七寸，廣二寸半。咽門重十兩（或作「十二兩」。），廣二寸半，至胃長一尺六寸。喉嚨重十二兩，廣二寸，長一尺二寸，九節。肛門重十二兩，大八寸，徑二寸大半，長二尺八寸，受穀九升三合八分合之一。"⟩
def q309 : Quote := ⟨"NJ53", 309, "五十三難曰：經言七傳（或曰「七」為「次」之誤。）者死，間藏者生，何謂也？"⟩
def q310 : Quote := ⟨"NJ53", 310, "然，七傳者，傳其所勝也。間藏者，傳其子也。何以言之？假令心病傳肺，肺傳肝，肝傳脾，脾傳腎，腎傳心，一藏不再傷，故言七傳者死也。假令心病傳脾，脾傳肺，肺傳腎，腎傳肝，肝傳心，是子母相傳，竟而復始，如環無端，故曰生也。"⟩
def q321 : Quote := ⟨"NJ53", 321, "五十六難曰：五藏之積，各有名乎？以何月何日得之？"⟩
def q322 : Quote := ⟨"NJ53", 322, "然，肝之積名曰肥氣，在左脇下，如覆杯，有頭足。久不愈，令人發咳逆、㾬（或作「痎」。）瘧，連歲不已。以季夏戊己日得之。何以言之？肺病傳於肝，肝當傳脾，脾季夏適王，王者不受邪，肝復欲還肺，肺不肯受，故留結為積。故知肥氣以季夏戊己日得之。"⟩
def q323 : Quote := ⟨"NJ53", 323, "心之積名曰伏梁，起齊上，大如臂，上至心下。久不愈，令人病煩心，以秋庚辛日得之。何以言之？腎病傳心，心當傳肺，肺以秋適王，王者不受邪，心復欲還腎，腎不肯受，故留結為積。故知伏梁以秋庚辛日得之。"⟩
def q324 : Quote := ⟨"NJ53", 324, "脾之積名曰痞氣，在胃脘，覆大如盤。久不愈，令人四肢不收，發黃疸，飲食不為肌膚。以冬壬癸日得之。何以言之？肝病傳脾，脾當傳腎，腎以冬適王，王者不受邪，脾復欲還肝，肝不肯受，故留結為積。故知痞氣以冬壬癸日得之。"⟩
def q325 : Quote := ⟨"NJ53", 325, "肺之積名曰息賁，在右脇下，覆大如杯。久不已，令人洒淅寒熱，喘咳，發肺壅。以春甲乙日得之。何以言之？心病傳肺，肺當傳肝，肝以春適王，王者不受邪，肺復欲還心，心不肯受，故留結為積。故知息賁以春甲乙日得之。"⟩
def q326 : Quote := ⟨"NJ53", 326, "腎之積，名曰賁豚，發於少腹，上至心下，若豚狀，或上或下無時。久不已，令人喘逆，骨痿，少氣，以夏丙丁日得之。何以言之？脾病傳腎，腎當傳心，心以夏適王，王者不受邪，腎復欲還脾，脾不肯受，故留結為積，故知賁豚以夏丙丁日得之。"⟩
def q327 : Quote := ⟨"NJ53", 327, "此是五積之要法也。"⟩
def q413 : Quote := ⟨"NJ75", 413, "七十五難曰：經言東方實，西方虛，瀉南方，補北方，何謂也？"⟩
def q414 : Quote := ⟨"NJ75", 414, "然，金木水火土，當更相平。東方木也，西方金也。木欲實，金當平之；火欲實，水當平之；土欲實，木當平之；金欲實，火當平之；水欲實，土當平之。東方肝也，則知肝實；西方肺也，則知肺虛。瀉南方火，補北方水。南方火，火者木之子也；北方水，水者木之母也，水勝火。子能令母實，母能令子虛，故瀉火補水，欲令金不得平木也。經曰不能治其虛，何問其餘，此之謂也。"⟩

def findings : List Finding := [
  { id := "NJ14.reversal", question := "十四难若把反此读为五个层次倒序，两端判断能否对应？"
    evidence := [q68, q69, q70]
    premises := ["沿用五损次序。反此按五组部位与病候一同逆序试读。只取末组所列终候，不把五层配给五种脉至数。"]
    result := "从上下终为骨痿不能起，从下上反排终为皮聚毛落。各与明载死候相合，调换方向不再符合该支。"
    status := .proved
    proofs := [``reverseOk, ``endSigns]
    data := orders },
  { id := "NJ14.endpoints", question := "十四难至于收病异读若只保留方向和端点，能否强定五层全部倒序？"
    evidence := [q68, q70]
    premises := ["异读不先指定收病的词义。不采完整倒序，只试保留同五组、首骨末皮毛的弱假设。重新排列的中间层仅作对照。"]
    result := "完整逆序和另一个保持端点的次序都符合上述假设，第二层分别为筋和血脉。两个死候不足以决定中间次序。"
    status := .insufficient
    proofs := [``reverseOk, ``endpointOk, ``middleOpen, ``endSigns]
    data := orders },
  { id := "NJ14.ability", question := "十四难三损的饮食不为肌肤与不能为肌肤可否互推？"
    evidence := [q70]
    premises := ["正文试记结果未成，异文试记能力不足。另加实际成就必有能力的解释，未规定有能力必然成就。"]
    result := "若实际成就必有相应能力，则无此能力可推出未成。反向可取有能力而未成的模型反驳。校读留不为作结果，不把它与能力不足互换。"
    status := .refuted
    proofs := [``abilityModels, ``inability, ``notConverse]
    data := records ["实际成就","有能力"] [["否","是"],["否","否"]] },
  { id := "NJ14.splitCount", question := "十四难再呼一至、再吸一至和呼吸再方一至，参照区间相同吗？"
    evidence := [q73, q75, q76]
    premises := ["先把呼、吸分为两个不重叠计数段，再对照底本注释合计方一至的读法。未将无魂一语的范围强行前移。","上部与下部的脉各要求明记有无。枝叶与根只作比喻。"]
    result := "分段各一至合两至，不等于两呼两吸合计方一至。能行可与着床或行尸的不同描述相容。只记上有下无不能推出不吐。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``distinctCounts, ``noSilence, ``disjointCounts]
    data := tableData counts [["再呼一至","再吸一至","分段计"],["再呼再吸","合计方一至","依底本断句","能行"],["上部有脉"],["上部有脉","下部无脉"]] },
  { id := "NJ14.imagery", question := "十五难四时取象和所名之脉怎样对应？夏脉盛、茂换读有何影响？"
    evidence := [q79, q80, q81, q82, q83, q84, q85]
    premises := ["将万物、枝叶、水凝之象作为答辞用来说明命名的前提。盛、茂列两条读法，共用后面的垂枝布叶和下曲。"]
    result := "五种输入与已有四季表所列脉形、脉名逐一相合。夏季换字不改变这一处所配来疾去迟与钩，未据此定义盛、茂处处同义。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``seasonNames]
    data := tableData imagery [["夏","万物盛","垂枝布叶下曲"],["夏","万物茂","垂枝布叶下曲"],["夏","万物盛"]] },
  { id := "NJ14.portraits", question := "十五难十二组脉象譬喻的平病死是否与胃气分级逐季对应？"
    evidence := [q86, q87, q88, q89, q90, q91, q92, q93, q94, q95]
    premises := ["把平病死前的成组描述作为本次核对单位，按原句合用，未据此证明每一词在别种读法中都必要。","每季按平、病、死配对，先核结果和季节再查给出的依据。"]
    result := "四季各三组，逐组用完整输入得原评语，撤去任一项后这组条件不再齐备。逐季得到相同的平病死排列。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``allPortraits]
    data := tableData portraits [["春","如循榆叶"],["夏","来而益数","如鸡举足"],["秋","按之萧索","如风吹毛"],["冬","来如解索","去如弹石"]] },
  { id := "NJ14.portraitLink", question := "十五难同判冬脉平，可否在两张条件表中互换输入？"
    evidence := [q95]
    premises := ["只给如雀之喙一组及微石一组各自的完整记录，不增加从评语反推征象的规则。"]
    result := "上大下兑、濡滑如雀之喙能判平，未触发微石支。只记微石能判平，未触发如雀之喙支。相同评语不能证明两组术语等价。"
    status := .refuted
    proofs := [``allPortraits, ``noExchange]
    data := Json.obj [("按象",tableData portraits [["冬","石","微见"],["冬","上大下兑","濡滑如雀之喙"]]),("按胃气分级",tableData NJ14.grading [["冬","石","微见"],["冬","上大下兑","濡滑如雀之喙"]])] },
  { id := "NJ14.spleen", question := "十五难脾衰的如雀之啄，可否当作冬脉如雀之喙？"
    evidence := [q95, q96]
    premises := ["雀喙、啄啄连属、雀啄三处按各自语境取词。脾衰的两喻分别试合读和分读。脾平和不可得见，衰乃见先按见必有衰。","四时以胃气为本保留在总括层，不从有无故字补作因果。"]
    result := "冬脉如雀之喙配上大下兑判平，啄啄连属配其中微曲判病。两者都不代替脾脉雀啄。仅记雀啄时合读不入、分读可入。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``bird, ``noExchange]
    data := tableData spleenSigns [["脾脉","如雀之啄","合读"],["脾脉","如雀之啄","分读"],["脾脉","濡滑如雀之喙","分读"]] },
  { id := "NJ14.sight", question := "十五难按见则衰读，脾衰能否必然反推脾脉可见？"
    evidence := [q96]
    premises := ["假设脾平和则不可见，见则衰。未把衰乃见直接读成充要条件。"]
    result := "脾衰时见与不见均可满足两条前提。若另有明确未衰，才由见则衰反推不见。"
    status := .insufficient
    proofs := [``weakSight, ``invisible]
    data := records ["平和","衰","见"] [["否","是","是"],["否","是","否"],["是","否","否"]] },
  { id := "NJ42.rearWater", question := "四十二难后段小肠水六升三合三合之大半，分数所辖怎样影响结果？"
    evidence := [q248, q250]
    premises := ["一升十合，一合二十四格。谷二斗四升单计。三种试读分别为另加三合之大半、比照前段另加一合之大半、三合复指而只取其大半。","大半先试一半，再试三分之二。两种试算均不校改正文。未确定读法时仍保留缺值。"]
    result := "按原数三合另加三合之大半，水量分别为六十四合半、六十五合。照前段一合为基数则为六十三合半、六十三又三分之二合。只取三合的大半则为六十一合半或六十二合。"
    status := .proved
    proofs := [``waterCases, ``corresponding, ``scaling]
    data := waterData },
  { id := "NJ42.extraBase", question := "四十二难保留额外三合作分数基量时，能否与一合为基量的读法等值？"
    evidence := [q248, q250]
    premises := ["两读共有六升三合，取同一正分数。只改变分数的基量，不以同一小肠之名强令两个记录等值。"]
    result := "三合与一合两种基量相差两倍分数项。只有分数项为零才相等。试取二分之一合时差一合，取三分之二合时差一又三分之一合。"
    status := .refuted
    proofs := [``waterCases, ``scaling, ``sameBase]
    data := waterData },
  { id := "NJ42.bore", question := "四十二难回肠、大肠和广肠各处径数的异文是否同步改变数值？"
    evidence := [q248, q250, q251]
    premises := ["一寸十分，一分六格。少半取三分之一。广肠与肛门的大半均按一寸的大半试读。异文分别据所在处取值。"]
    result := "回肠和大肠正文径均八十格，异文分别九十和六十格。广肠正文与二寸半异文仅当一寸之大半为三十格时同值。肛门按同一分数读时数值相合，部位仍分记。"
    status := .proved
    proofs := [``diameterReadings, ``diameterChange]
    data := diameterData },
  { id := "NJ42.curves", question := "四十二难十六曲或盛精汁三合能否唯一定位并互换其余属性？"
    evidence := [q249, q250]
    premises := ["分开数量、方向、部位和所藏。齐在右回处暂读脐。"]
    result := "小肠与大肠均十六曲，左右回向不同。心和胆均记盛精汁三合，不能由此给胆移入心所藏神的记录。"
    status := .refuted
    proofs := [``compatible_table, ``exact_inputs, ``differentMeasures]
    data := tableData dimensions [["小肠"],["大肠"],["十六曲"],["心"],["胆"]] },
  { id := "NJ53.steps", question := "五十三难把传按边计或把起点也计入七项，分别止于何处？"
    evidence := [q309, q310]
    premises := ["假令心病，先沿传所胜明列之边。若续行，假设同一后继规则继续有效。七次边与含起点七项分读。"]
    result := "正文五次传递、六个位置，末返心。含起点数到第七项须再传一次至肺。以七次传递计须再传两次至肝。续出的一至两步并非原例明载。"
    status := .proved
    proofs := [``quotedPath, ``NJ53.only_edge]
    data := steps },
  { id := "NJ53.successive", question := "五十三难七或为次，若只要求依次传其所胜，能否确定恰好七次？"
    evidence := [q309, q310]
    premises := ["试取次为依次传递。前缀必须符合假令的全部五条边，后续允许沿所胜继续，未定停止条件。"]
    result := "止于第五步或第七步都保留原例的完整次序。按此次读不能唯一确定七步。校读取含起点七个位置，另见本批七传复算。"
    status := .insufficient
    proofs := [``quotedPath, ``unspecifiedSteps]
    data := steps },
  { id := "NJ53.explicitLimit", question := "五十三难若认定列举穷尽全部传递，能否同时认定恰有七次？"
    evidence := [q309, q310]
    premises := ["采用一次传递算一条边。额外要求原例列尽全部边，且七字给出精确次数。"]
    result := "每种要求单独均可满足。两者并取时，同一计数同时等于五和七，产生矛盾。只发生在这两项附加解释下。"
    status := .conflict
    proofs := [``quotedPath, ``unspecifiedSteps, ``exhausted]
    data := steps },
  { id := "NJ53.reinjury", question := "五十三难一脏不再伤，何时会和返心冲突？"
    evidence := [q309, q310]
    premises := ["按每个列名脏各伤一次试读。另加起点心病和回到心都各记一次受伤，并计入同一病程。"]
    result := "只记到访时起点心和末项心重名，去头或去尾则各名不重。若每次出现都算独立受伤，心受伤两次，与一次假设冲突。不能直接据返心肯定再伤。"
    status := .conflict
    proofs := [``onceModel, ``countsHeart, ``secondInjury]
    data := steps },
  { id := "NJ53.season", question := "五十六难五积的时日分别对应来传者、留结者还是当传者？"
    evidence := [q321, q322, q323, q324, q325, q326, q327]
    premises := ["按五例各自的解释，将适王的脏定在当传位置。季和日干分别登记。季夏与夏不合并。"]
    result := "肥气、伏梁、痞气、息贲、贲豚五例的第三个脏分别配季夏戊己、秋庚辛、冬壬癸、春甲乙、夏丙丁。将肥气移配秋庚辛不能通过。"
    status := .proved
    proofs := [``NJ53.edgesOk, ``allTimes]
    data := calendar },
  { id := "NJ53.return", question := "五十六难当传者适王且已欲还，能否省去来者不受而断留结？"
    evidence := [q322, q323, q324, q325, q326]
    premises := ["适王推出当传者不受。欲还与原来传病者是否受还分开。留结取已来传、当传者不受、欲还和来者不受四项同具。"]
    result := "已有来传、适王、欲还时，假设来者受还而不留结仍满足两条条件。故不能省去来者不受。这个反例只检验删项后的规则。"
    status := .refuted
    proofs := [``possibleStasis, ``held, ``notEnough]
    data := tableData NJ53.blocked [["来传","当传者适王不受","欲还"],["来传","当传者适王不受","欲还","来者不受"]] },
  { id := "NJ75.tending", question := "七十五难据东方实、西方虚能否直接推出金当平木？"
    evidence := [q413, q414]
    premises := ["本问两项方位实虚给出泻南火、补北水和所欲达到的目标。一般当平规则另以木欲实为前提。","东方实是否同时满足木欲实作为可撤去的解释。"]
    result := "不加联系时可以有东方实、西方虚及其目的而木欲实不成立，因而不能保证金当平木。加上联系则当平和欲令不得平木同时有据。"
    status := .refuted
    proofs := [``flexible, ``noLink, ``distinctRoles]
    data := roles },
  { id := "NJ75.purpose", question := "七十五难已知金当平木及欲令金不得平木，能判定金实际上平木吗？"
    evidence := [q413, q414]
    premises := ["额外接受东方实引出木欲实。将当作一般要求，将欲令作具体目的。先不给任何一条添加实际成就的条件。"]
    result := "相同要求与目的下，任一给定时点金平木或未平木均有模型。不能把泻火补水的目的当成已实现的结果。"
    status := .insufficient
    proofs := [``flexible, ``distinctRoles, ``twoRealities]
    data := roles },
  { id := "NJ75.realization", question := "七十五难在哪些附加假设下，金当平木和金不得平木导致矛盾？"
    evidence := [q413, q414]
    premises := ["同一对象上以东方实引出木欲实。再把当平解释为必平，把欲令不得平木解释为目的必然实现，且两者都指向同一时点同一结果。","不改不得平木的原字。先用两个不同时点验证可相容性。"]
    result := "若两项实际结果指向不同时点，则有先平后不平的模型。再要求同一时点全部实现，才推出既平又不平。这个冲突不能用于裁定底本文字。"
    status := .conflict
    proofs := [``flexible, ``separateTimes, ``simultaneous]
    data := Json.obj [("原条件",roles), ("分时见证",records ["时点","金平木"] [["一","是"],["二","否"]])] },
  { id := "NJ75.family", question := "七十五难子能令母实、母能令子虚能否直接判定木已实或已虚？"
    evidence := [q414]
    premises := ["把火、水分别代入木的子、母。能为可能性。实际成就要求有能力，不把能力当作自动成就。","另试固定同一对象、同一时点的实与虚不兼有。未作虚实必居一端的假设。"]
    result := "可分别得到火能令木实、水能令木虚。即使两种能力都认可，木实、木虚、二者均未实现三例仍能成立。经末反问未改成禁止其他治疗。"
    status := .insufficient
    proofs := [``compatible_table, ``exact_inputs, ``abilityOnly, ``differentEffects, ``resolveFamily]
    data := Json.obj [("条件",tableData family [["南火","火为木之子","子能令母实"],["北水","水为木之母","母能令子虚"],["泻南火","补北水"]]), ("实际实现的三种试例",records ["木实","木虚"] [["是","否"],["否","是"],["否","否"]])] },
  { id := "NJ14.separateVariants", question := "十四难五至和三呼两处困或死，是否必须同步取字？"
    evidence := [q68, q73, q74]
    premises := ["两处异文分设开关，不假定出自同一版本。四乎暂读四呼。另一问一呼一吸各五至保留独立的大小条件。"]
    result := "两处分别取正文或异文，共有四个条件组合。混合取字会使一呼五至与三呼一至的判断不同，命绝两支不受影响。未将前问的异文改写到后问。"
    status := .proved
    proofs := [``twoVariants, ``separateWitness]
    data := variantData }]

end MedicalHarness.Studies.NJMore
