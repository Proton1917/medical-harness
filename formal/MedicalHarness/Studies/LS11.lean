import MedicalHarness.Research

namespace MedicalHarness.Studies.LS11
open MedicalHarness.Research MedicalHarness.Export

def pairs : List (String × String) :=
  [("足太陽","足少陰"), ("足少陽","足厥陰"), ("足陽明","足太陰"),
   ("手太陽","手少陰"), ("手少陽","手心主"), ("手陽明","手太陰")]

def rivers : List (String × String × String) :=
  [("足太陽","清水","膀胱"), ("足少陽","渭水","膽"), ("足陽明","海水","胃"),
   ("足太陰","湖水","脾"), ("足少陰","汝水","腎"), ("足厥陰","澠水","肝"),
   ("手太陽","淮水","小腸"), ("手少陽","漯水","三焦"), ("手陽明","江水","大腸"),
   ("手太陰","河水","肺"), ("手少陰","濟水","心"), ("手心主","漳水","心包")]

def members := pairs.flatMap fun (a,b) => [a,b]

set_option maxRecDepth 2048 in
theorem match_registers : members.Nodup ∧ members.length = 12 ∧
    (rivers.map Prod.fst).Nodup ∧ (rivers.map (·.2.1)).Nodup ∧
    rivers.all (fun r => members.contains r.1) ∧ members.all ((rivers.map Prod.fst).contains) :=
  by decide

/-- 表内配对不规定水系的连通性。 -/
def Join (connected : String → String → Prop) : Prop :=
  ∀ a b r s o p, (a,b) ∈ pairs → (a,r,o) ∈ rivers → (b,s,p) ∈ rivers → connected r s

theorem water_open : Join (fun _ _ => True) ∧ ¬Join (fun a b => a = b) := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ => trivial, fun h => ?_⟩
  have bad := h "足太陽" "足少陰" "清水" "汝水" "膀胱" "腎" (by decide) (by decide) (by decide)
  exact (by decide : "清水" ≠ "汝水") bad

def feet : List (String × Nat × Nat) :=
  [("足陽明",6,10), ("足太陽",5,7), ("足少陽",4,5), ("足太陰",3,4),
   ("足少陰",2,3), ("足厥陰",1,2)]

def Hand (fen breaths : Nat) := fen ≤ 2 ∧ breaths ≤ 1

theorem limits : Hand 1 1 ∧ Hand 2 1 ∧
    feet.all (fun (_,_,b) => 1 < b) := by simp [Hand, feet]

theorem foot_not_hand {c : String} {f b : Nat} (h : (c,f,b) ∈ feet) : ¬Hand f b := by
  have bound := List.all_eq_true.mp limits.2.2 _ h
  simp [Hand] at *
  omega

def findings : List Finding := [
  { id := "LS11.water"
    question := "经别的配对能否直接转成相应水系的相接关系？"
    evidence := [⟨"LS11", 2280, "足太陽之正，別入於膕中，其一道下尻五寸，別入於肛，屬於膀胱，散之腎，循膂，當心入散。直者，從膂上出於項，復屬於太陽，此為一經也。"⟩,
      ⟨"LS11", 2281, "足少陰之正，至膕中，別走太陽而合，上至腎，當十四顴（椎），出屬帶脈。直者，繫舌本，復出於項，合於太陽。此為一合，成以諸陰之別，皆為正也。"⟩,
      ⟨"LS11", 2282, "足少陽之正，繞髀，入毛際，合於厥陰。別者，入季脇之間，循胸裏，屬膽，散之，上肝，貫心以上挾咽，出頤頷中，散於面，繫目系，合少陽於外眥也。"⟩,
      ⟨"LS11", 2283, "足厥陰之正，別跗上，上至毛際，合於少陽，與別俱行。此為一（二）合也。"⟩,
      ⟨"LS11", 2284, "足陽明之正，上至髀，入於腹裏，屬胃，散之脾，上通於心，上循咽，出於口，上頞䪼，還繫目系，合於陽明也。"⟩,
      ⟨"LS11", 2285, "足太陰之正，上至髀，合於陽明，與別俱行，上結於咽，貫舌中。此為三合也。"⟩,
      ⟨"LS11", 2286, "手太陽之正，指地，別於肩解，入腋走心，繫小腸也。"⟩,
      ⟨"LS11", 2287, "手少陰之正，別入於淵液兩筋之間，屬於心，上走喉嚨，出於面，合目內眥。此為四合也。"⟩,
      ⟨"LS11", 2288, "手少陽之正，指天，別於巔，入缺盆，下走三焦，散於胸中也。"⟩,
      ⟨"LS11", 2289, "手心主之正，別下淵液三寸，入胸中，別屬三焦，出循喉嚨，出耳後，合少陽完骨之下。此為五合也。"⟩,
      ⟨"LS11", 2290, "手陽明之正，從手循膺乳，別於肩髃，入柱骨，下走大腸，屬於肺，上循喉嚨，出缺盆，合於陽明也。"⟩,
      ⟨"LS11", 2291, "手太陰之正，別入淵液少陰之前，入走肺，散之太陽，上出缺盆，循喉嚨，復合陽明。此六合也。"⟩,
      ⟨"LS11", 2299, "足太陽外合於清水，內屬於膀胱，而通水道焉。"⟩,
      ⟨"LS11", 2300, "足少陽外合於渭水，內屬於膽。"⟩,
      ⟨"LS11", 2301, "足陽明外合於海水，內屬於胃。"⟩,
      ⟨"LS11", 2302, "足太陰外合於湖水，內屬於脾。"⟩,
      ⟨"LS11", 2303, "足少陰外合於汝水，內屬於腎。"⟩,
      ⟨"LS11", 2304, "足厥陰外合於澠水，內屬於肝。"⟩,
      ⟨"LS11", 2305, "手太陽外合於淮水，內屬於小腸，而水道出焉。"⟩,
      ⟨"LS11", 2306, "手少陽外合於漯水，內屬於三焦。"⟩,
      ⟨"LS11", 2307, "手陽明外合於江水，內屬於大腸。"⟩,
      ⟨"LS11", 2308, "手太陰外合於河水，內屬於肺。"⟩,
      ⟨"LS11", 2309, "手少陰外合於濟水，內屬於心。"⟩,
      ⟨"LS11", 2310, "手心主外合於漳水，內屬於心包。"⟩,
      ⟨"LS11", 2311, "凡此五藏六府十二經水者，外有源泉，而內有所稟，此皆內外相貫，如環無端，人經亦然。故天為陽，地為陰，腰以上為天，腰以下為地。故海以北者為陰，湖以北者為陰中之陰，漳以南者為陽，河以北至漳者為陽中之陰，漯以南至江者為陽中之太陽，此一隅之陰陽也，所以人與天地相參也。"⟩]
    premises := ["六合按相邻两经之正分组，保留一（二）校记，不据此断各组在相同部位相接。",
      "外合与内属分别投影。水系相接另设关系，如环无端不指定任何两水直接相接。"]
    result := "两表经名双向无漏。清水和汝水所应两经同组，水系关系取全通或仅自通时，两表不变而迁移结果不同。"
    status := .insufficient
    proofs := [``match_registers, ``water_open]
    data := Json.obj [("pairs",.rows (pairs.map fun (a,b) => .strings [a,b])),
      ("rivers",.rows (rivers.map fun (a,b,c) => .strings [a,b,c]))] },
  { id := "LS11.scales"
    question := "足经所列尺度能否直接共用手经上限？"
    evidence := [⟨"LS11", 2313, "歧伯答曰：足陽明，五藏六府之海也，其脈大，血多氣盛，熱壯刺此者，不深弗散，不留不寫也。足陽明刺深六分，留十呼。足太陽深五分，留七呼。足少陽深四分，留五呼。足太陰深三分，留四呼。足少陰深二分，留三呼。足厥陰深一分，留二呼。手之陰陽，其受氣之道近，其氣之來疾，其刺深者，皆無過二分，其留皆無過一呼。其少長大小肥瘦，以心撩之，命曰法天之常。灸之亦然。灸而過此者，得惡火則骨枯脈濇，刺而過此者，則脫氣。"⟩,
      ⟨"LS11", 2315, "歧伯答曰：其可為量度者，取其中度也，不甚脫肉而血氣不衰也。若夫度之人，痟瘦而形肉脫者，惡可以量度刺乎。審切循捫按，視其寒溫盛衰而調之，是謂因適而為之真也。"⟩]
    premises := ["深度按分，留时按呼。中度人为尺度参照，手经取双重上限，保留个体调整限制。"]
    result := "手经一分一呼与二分一呼均满足上限。足经六项的留时均超过一呼，单看分数会漏掉差异。"
    status := .refuted
    proofs := [``limits, ``foot_not_hand]
    data := Json.rows (feet.map fun (n,f,b) =>
      .obj [("raw",.str n),("fen",.num f),("breaths",.num b)]) }]

end MedicalHarness.Studies.LS11
