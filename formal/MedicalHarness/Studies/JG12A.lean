import MedicalHarness.Studies.JGReason

namespace MedicalHarness.Studies.JG12A
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore MedicalHarness.Studies.JGReason

def q2168 : Quote := ⟨"JG12A", 2168, "〔12.1〕問曰：夫飲有四，何謂也？師曰：有痰飲，有懸飲，有溢飲，有支飲。"⟩
def q2170 : Quote := ⟨"JG12A", 2170, "〔12.2〕問曰：四飲何以為異？師曰：其人素盛今瘦，水走腸間，瀝瀝有聲，謂之痰飲；飲後水流在脅下，咳唾引痛，謂之懸飲；飲水流行，歸於四肢，當汗出而不汗出，身體疼重，謂之溢飲；咳逆倚息，短氣不得臥，其形如腫，謂之支飲。"⟩
def q2172 : Quote := ⟨"JG12A", 2172, "〔12.3〕水在心，心下堅築，短氣，惡水不欲飲。"⟩
def q2174 : Quote := ⟨"JG12A", 2174, "〔12.4〕水在肺，吐涎沫，欲飲水。"⟩
def q2176 : Quote := ⟨"JG12A", 2176, "〔12.5〕水在脾，少氣身重。"⟩
def q2178 : Quote := ⟨"JG12A", 2178, "〔12.6〕水在肝，脅下支滿，嚏而痛。"⟩
def q2180 : Quote := ⟨"JG12A", 2180, "〔12.7〕水在腎，心下悸。"⟩
def q2182 : Quote := ⟨"JG12A", 2182, "〔12.8〕夫心下有留飲，其人背寒冷如手大。"⟩
def q2184 : Quote := ⟨"JG12A", 2184, "〔12.9〕留飲者，脅下痛引缺盆，咳嗽則輒已。（一作轉甚。）"⟩
def q2186 : Quote := ⟨"JG12A", 2186, "〔12.10〕胸中有留飲，其人短氣而渴；四肢歷節痛，脈沉者，有留飲。"⟩
def q2188 : Quote := ⟨"JG12A", 2188, "〔12.11〕膈上病痰，滿喘咳吐，發則寒熱，背痛腰疼，目泣自出，其人振振身瞤劇，必有伏飲。"⟩
def q2190 : Quote := ⟨"JG12A", 2190, "〔12.12〕夫病人飲水多，必暴喘滿。凡食少飲多，水停心下。甚者則悸，微者短氣。"⟩
def q2191 : Quote := ⟨"JG12A", 2191, "脈雙弦者寒也，皆大下後善虛。脈偏弦者飲也。"⟩
def q2193 : Quote := ⟨"JG12A", 2193, "〔12.13〕肺飲不弦，但苦喘短氣。"⟩
def q2195 : Quote := ⟨"JG12A", 2195, "〔12.14〕支飲亦喘而不能臥，加短氣。其脈平也。"⟩
def q2197 : Quote := ⟨"JG12A", 2197, "〔12.15〕病痰飲者，當以溫藥和之。"⟩
def q2199 : Quote := ⟨"JG12A", 2199, "〔12.16〕心下有痰飲，胸脅支滿，目眩。苓桂朮甘湯主之。"⟩
def q2204 : Quote := ⟨"JG12A", 2204, "〔12.17〕夫短氣有微飲，當從小便去之，苓桂朮甘湯主之；（方見上。）腎氣丸亦主之。（方見腳氣中。）"⟩
def q2206 : Quote := ⟨"JG12A", 2206, "〔12.18〕病者脈伏，其人欲自利，利反快，雖利，心下續堅滿，此為留飲欲去故也，甘遂半夏湯主之。"⟩
def q2211 : Quote := ⟨"JG12A", 2211, "〔12.19〕脈浮而細滑，傷飲。"⟩
def q2213 : Quote := ⟨"JG12A", 2213, "〔12.20〕脈弦數，有寒飲，冬夏難治。"⟩

def branches : List Branch := [
  ⟨q2168, ["篇首四饮"], "痰饮、悬饮、溢饮、支饮", "正文"⟩,
  ⟨q2170, ["素盛今瘦","水走肠间","沥沥有声"], "痰饮", "正文"⟩,
  ⟨q2170, ["饮后","水流胁下","咳唾引痛"], "悬饮", "正文"⟩,
  ⟨q2170, ["饮水流行归于四肢","当汗出而不汗出","身体疼重"], "溢饮", "正文"⟩,
  ⟨q2170, ["咳逆倚息","短气","不得卧","形如肿"], "支饮", "正文"⟩,
  ⟨q2172, ["水在心"], "心下坚筑、短气、恶水不欲饮", "正文"⟩,
  ⟨q2174, ["水在肺"], "吐涎沫、欲饮水", "正文"⟩,
  ⟨q2176, ["水在脾"], "少气身重", "正文"⟩,
  ⟨q2178, ["水在肝"], "胁下支满、嚏而痛", "正文"⟩,
  ⟨q2180, ["水在肾"], "心下悸", "正文"⟩,
  ⟨q2182, ["心下有留饮"], "背冷如手大", "正文"⟩,
  ⟨q2184, ["留饮"], "胁下痛引缺盆", "正文"⟩,
  ⟨q2184, ["留饮","咳嗽","依正文"], "辄已", "正文"⟩,
  ⟨q2184, ["留饮","咳嗽","依异文"], "转甚", "一作"⟩,
  ⟨q2186, ["胸中有留饮"], "短气而渴", "正文"⟩,
  ⟨q2186, ["四肢历节痛","脉沉"], "留饮", "正文"⟩,
  ⟨q2188, ["膈上病痰","满喘咳吐","发则寒热","背痛腰疼","目泣自出","身瞤剧"], "伏饮", "正文"⟩,
  ⟨q2190, ["饮水多"], "暴喘满", "正文"⟩,
  ⟨q2190, ["食少","饮多"], "水停心下", "正文"⟩,
  ⟨q2190, ["食少","饮多","甚"], "悸", "正文"⟩,
  ⟨q2190, ["食少","饮多","微"], "短气", "正文"⟩,
  ⟨q2191, ["脉双弦"], "寒", "正文"⟩,
  ⟨q2191, ["脉偏弦"], "饮", "正文"⟩,
  ⟨q2193, ["肺饮"], "不弦、喘短气", "正文"⟩,
  ⟨q2195, ["支饮"], "喘、不能卧、短气、脉平", "正文"⟩,
  ⟨q2197, ["痰饮"], "温药和之", "正文"⟩,
  ⟨q2199, ["心下有痰饮","胸胁支满","目眩"], "苓桂术甘汤", "正文"⟩,
  ⟨q2204, ["短气","微饮"], "苓桂术甘汤", "正文"⟩,
  ⟨q2204, ["短气","微饮"], "肾气丸", "正文"⟩,
  ⟨q2206, ["脉伏","欲自利","利反快","心下续坚满"], "留饮欲去，甘遂半夏汤", "正文"⟩,
  ⟨q2211, ["脉浮","脉细滑"], "伤饮", "正文"⟩,
  ⟨q2213, ["脉弦数"], "寒饮", "正文"⟩,
  ⟨q2213, ["脉弦数","冬"], "难治", "正文"⟩,
  ⟨q2213, ["脉弦数","夏"], "难治", "正文"⟩]

def trials : List Context := [
  ["篇首四饮"],
  ["留饮","咳嗽","依正文"],
  ["留饮","咳嗽","依异文"],
  ["食少","饮多"],
  ["短气","微饮"],
  ["脉弦数"],
  ["脉弦数","冬"]]

theorem compatible (x : Context) : MedicalHarness.Evidence.Valid (rules branches) x (· ∈ outcomes branches x) := by
  unfold outcomes
  rw [← bridge]
  exact MedicalHarness.Evidence.witness _ _

theorem verified : branches.all test = true := all_tests branches

theorem comparisons : trials.map (outcomes branches) =
    [["痰饮、悬饮、溢饮、支饮"],["胁下痛引缺盆","辄已"],["胁下痛引缺盆","转甚"],["水停心下"],["苓桂术甘汤","肾气丸"],["寒饮"],["寒饮","难治"]] := by decide

def four := ["痰饮","悬饮","溢饮","支饮"]
def initial := (branches.drop 1).take 4
theorem classified : initial.map Branch.conclusion = four ∧ four.Nodup ∧
    initial.map (fun b => outcomes initial b.needs) = four.map (fun t => [t]) := by decide
theorem otherNames :
    ∀ t ∈ ["留饮","伏饮","寒饮"], t ∉ four := by
  simp [four]
theorem counter : ¬∀ stem : String, stem ++ "饮" ∈ four :=
  fun h => otherNames "留饮" (by simp) (h "留")

def findings : List Finding := [
  { id := "JG12A.branches"
    question := "四饮名录是否需要因后文出现留饮等词而增项？"
    evidence := [q2168, q2170, q2172, q2174, q2176, q2178, q2180, q2182, q2184, q2186, q2188, q2190, q2191, q2193, q2195, q2197, q2199, q2204, q2206, q2211, q2213]
    premises := ["逐条核对摘录中的条件，缺项表示没有该项依据。下列结论仅在本表给定读法中解释。","第一条按封闭名录核对。后文的病位和修饰语另记，留饮条正文与一作本分别启用。"]
    result := "第二条四个定义分支分别能命中一个名录项。留饮、伏饮和寒饮没有作为第一条的独立名录项。两种咳嗽后读法结论不同。"
    status := .proved
    proofs := [``verified, ``compatible, ``comparisons, ``exact_select, ``exact_support, ``withdraw, ``JGReason.exact, ``classified, ``otherNames, ``counter]
    data := report branches trials }
  , { id := "JG12A.roster"
      question := "凡带饮字的名称是否都属于篇首四个名称？"
      evidence := [q2168, q2170, q2182, q2188, q2213]
      premises := ["第一条按封闭名录核对。后文的病位和修饰语另记，留饮条正文与一作本分别启用。","只检验名录中的字面成员关系，未决定后文术语是否为其中的亚型。"]
      result := "留饮是反例。四种判断与原列名录顺序一致，三种后文名称都不在这张明列名单。"
      status := .refuted
      proofs := [``compatible, ``classified, ``otherNames, ``counter]
      data := Json.array (trials.map (traceJson branches)) }]

end MedicalHarness.Studies.JG12A
