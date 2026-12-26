import MedicalHarness.Research

namespace MedicalHarness.Studies.LS33
open MedicalHarness.Research MedicalHarness.Export

def seas : List (String × String × String) :=
  [("氣海","氣滿胸中","氣少不足以言"), ("血海","常想其身大","常想身小"),
   ("水穀之海","腹滿","飢不受穀食"), ("髓海","輕勁多力","腦轉耳鳴")]
def named := [("水穀之海","胃"), ("十二經之海","衝脈"), ("氣海","膻中"), ("髓海","腦")]

def extract (sea : String) (excess : Option Bool) :=
  (seas.find? (fun x => x.1 == sea)).bind fun (_,a,b) =>
    excess.map (fun high => if high then a else b)

theorem valid : (seas.map Prod.fst).Nodup ∧
    seas.all (fun (s,a,b) => extract s (some true) == some a &&
      extract s (some false) == some b && extract s none == none && a != b) ∧
    extract "十二經之海" (some true) = none := by decide

def SiteLaw (site : String → String) := ∀ s o, (s,o) ∈ named → site s = o

def site (v : String) : String → String
  | "髓海" => "腦"
  | "氣海" => "膻中"
  | "水穀之海" => "胃"
  | "十二經之海" => "衝脈"
  | _ => v

theorem compatible (v : String) : SiteLaw (site v) := by
  intro s o h
  simp [named] at h
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl

theorem unknown : (SiteLaw (site "衝脈") ∧ site "衝脈" "血海" = "衝脈") ∧
    (SiteLaw (site "未定") ∧ site "未定" "血海" ≠ "衝脈") :=
  ⟨⟨compatible _,rfl⟩,compatible _,by decide⟩

def Flow (blocked retained swelling overflow water : Prop) :=
  (blocked → retained) ∧ (retained → swelling) ∧ (swelling ∧ overflow → water)

theorem conditional :
    Flow True True True True True ∧ Flow True True True False False := by simp [Flow]

theorem water_path {a b c d e : Prop} (f : Flow a b c d e) (h : a) (o : d) : e :=
  f.2.2 ⟨f.2.1 (f.1 h),o⟩


def unrest (heart spleen sleepless : Prop) :=
  (heart → sleepless) ∧ (spleen → sleepless)

theorem shared_sign : unrest True False True ∧ unrest False True True := by simp [unrest]

def findings : List Finding := [
  { id := "LS33.sea"
    question := "血海是否由篇中四条定位直接确认为冲脉？"
    evidence := [⟨"LS33", 2490, "黃帝問於歧伯曰：余聞刺法於夫子，夫子之所言，不離於營衛血氣。夫十二經脈者，內屬於府藏，外絡於肢節，夫子乃合之於四海乎。歧伯答曰：人亦有四海，十二經水，經水者，皆注於海，海有東南西北，命曰四海。黃帝曰：以人應之奈何。歧伯曰：人有髓海，有血海，有氣海，有水穀之海，凡此四者，以應四海也。黃帝曰：遠乎哉。夫子之合人天地四海也，願聞應之奈何。歧伯答曰：必先明知陰陽表裏榮輸所在，四海定矣。"⟩,
      ⟨"LS33", 2491, "黃帝曰：定之奈何。歧伯曰：胃者水穀之海，其輸上在氣街，下至三里。衝脈者，為十二經之海，其輸上在於大杼，下出於巨虛之上下廉。膻中者，為氣之海，其輸上在柱骨之上下，前在於人迎。腦為髓之海，其輸上在於其蓋，下在風府。黃帝曰：凡此四海者，何利何害，何生何敗。歧伯曰：得順者生，得逆者敗，知調者利，不知調者害。"⟩,
      ⟨"LS33", 2492, "黃帝曰：四海之逆順奈何。歧伯曰：氣海有餘者，氣滿胸中，悗息面赤。氣海不足，則氣少不足以言。血海有餘，則常想其身大，怫然不知其所病。血海不足，亦常想身小，狹然不知其所病。水穀之海有餘，則腹滿。水穀之海不足，則飢不受穀食。髓海有餘，則輕勁多力，自過其度。髓海不足，則腦轉耳鳴，脛痠眩冒，目無所見，懈怠安臥。黃帝曰：余已聞逆順，調之奈何。歧伯曰：審守其輸，而調其虛實，無犯其害，順者得復。逆者必敗。黃帝曰：善。"⟩]
    premises := ["气之海与气海、髓之海与髓海先按同段同义。血海与十二经之海保留两种名称，不加四项穷尽且一一对应。",
      "有余与不足按明文各取一候，未载返回空值。天地方位只是比拟。"]
    result := "四组有余、不足、未载共十二次取值均核对。冲脉明列为十二经之海。血海对应冲脉或另取不同值都满足三项直接对应及冲脉条。"
    status := .insufficient
    proofs := [``valid, ``compatible, ``unknown]
    data := Json.rows (seas.map fun (s,_,_) => .obj [("raw",.str s),
        ("excess",.optional Json.str (extract s (some true))),
        ("deficient",.optional Json.str (extract s (some false))),
        ("unrecorded",.optional Json.str (extract s none))]) },
  { id := "LS33.water"
    question := "下焦胀即能推出水胀吗？"
    evidence := [⟨"LS33", 2508, "黃帝問於歧伯曰：水穀入於口，輸於腸胃，其液別為五，天寒衣薄，則為溺與氣，天熱衣厚則為汗，悲哀氣并則為泣，中熱胃緩則為唾，邪氣內逆，則氣為之閉塞而不行，不行則為水脹，余知其然也，不知其所由生，願聞其道。"⟩,
      ⟨"LS33", 2510, "陰陽氣道不通，四海塞閉，三焦不寫，津液不化，水穀并於腸胃之中，別於迴腸，留於下焦，不得滲膀胱，則下焦脹，水溢則為水脹"⟩]
    premises := ["气道不通至津液不化合记为阻滞，继以水谷并而下留不得渗，后接下焦胀。水溢作同段附加条件。"]
    result := "保留水溢可推水胀。仅有下焦胀时，一例水溢成水胀，一例未溢而不成。"
    status := .refuted
    proofs := [``conditional, ``water_path]
    data := Json.strings ["阻滞","下留不得渗","下焦胀","水溢","水胀"] },
  { id := "LS33.site"
    question := "见卧不安可定心胀吗？"
    evidence := [⟨"LS33", 2497, "故氣亂於心，則煩心密嘿，俛首靜伏。"⟩,
      ⟨"LS33", 2502, "夫脹者，皆在於藏府之外"⟩,
      ⟨"LS33", 2503, "夫心脹者，煩心短氣。臥不安。肺脹者，虛滿而喘欬。肝脹者，脇下滿而痛引小腹。脾脹者，善噦，四肢煩悗，體重不能勝衣，臥不安。"⟩]
    premises := ["心胀与脾胀各取卧不安一候。胀之所舍与命名部位分开，五乱的气乱于心另记。"]
    result := "只具脾胀与只具心胀的两种赋值都可见卧不安，不能单从此候反推心胀。"
    status := .refuted
    proofs := [``shared_sign]
    data := Json.strings ["心胀","脾胀","卧不安"] }]

end MedicalHarness.Studies.LS33
