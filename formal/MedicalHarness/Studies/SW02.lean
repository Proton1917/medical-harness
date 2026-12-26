import MedicalHarness.Research
import MedicalHarness.Prevention

namespace MedicalHarness.Studies.SW02
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Prevention
inductive Season where
  | spring | summer | autumn | winter
  deriving DecidableEq

def Season.next : Season → Season
  | .spring => .summer
  | .summer => .autumn
  | .autumn => .winter
  | .winter => .spring

structure Response where
  name : String
  nurture : String
  organ : String
  change : String
  later : String
  lacking : String
  extra : Option (Season × String) := none

def response : Season → Response
  | .spring => ⟨"春", "生", "肝", "少阳不生，肝气内变", "寒变", "长", none⟩
  | .summer => ⟨"夏", "长", "心", "太阳不长，心气内洞", "痎疟", "收", some (.winter,"重病")⟩
  | .autumn => ⟨"秋", "收", "肺", "太阴不收，肺气焦满", "飧泄", "藏", none⟩
  | .winter => ⟨"冬", "藏", "肾", "少阴不藏，肾气独沉", "痿厥", "生", none⟩

/-- 逐季编号。逆与从只作为两个前提，不用未记录的逆推出从。 -/
structure Cycle where
  atTime : Nat → Season
  conforms : Nat → Prop
  violates : Nat → Prop
  effect : Nat → String → Prop
  spared : Nat → Prop

def Reading (c : Cycle) :=
  (∀ t, c.atTime (t+1) = (c.atTime t).next) ∧
  (∀ t, c.conforms t → c.spared t) ∧
  (∀ t, c.violates t →
    let r := response (c.atTime t)
    c.effect (t+1) r.later ∧ ∀ p, r.extra = some p → c.effect (t+2) p.2)

def sample : Cycle :=
  ⟨fun n => Nat.rec .summer (fun _ s => Season.next s) n, (· = 1), (· = 0),
   fun t x => (t = 1 ∧ x = "痎疟") ∨ (t = 2 ∧ x = "重病"), (· = 1)⟩

theorem coherent : Reading sample := by
  refine ⟨fun _ => rfl, fun _ h => h, ?_⟩
  rintro _ rfl
  refine ⟨Or.inl ⟨rfl,rfl⟩, ?_⟩
  intro p hp
  change some (Season.winter, "重病") = some p at hp
  cases hp
  exact Or.inr ⟨rfl, rfl⟩

theorem correspondence (s : Season) :
    (response s).lacking = (response s.next).nurture ∧ s.next ≠ s ∧
    s.next.next.next.next = s := by cases s <;> decide

theorem delayed {c : Cycle} {t : Nat} (h : Reading c) (v : c.violates t) :
    (response (c.atTime t)).lacking = (response (c.atTime (t+1))).nurture ∧
    c.effect (t+1) (response (c.atTime t)).later := by
  rw [h.1]
  exact ⟨(correspondence _).1, (h.2.2 t v).1⟩

theorem summer {c : Cycle} {t : Nat} (h : Reading c) (v : c.violates t)
    (s : c.atTime t = .summer) :
    c.atTime (t+2) = .winter ∧ c.effect (t+2) "重病" := by
  refine ⟨by rw [h.1, h.1, s]; rfl, (h.2.2 t v).2 (.winter,"重病") ?_⟩
  rw [s]
  rfl

theorem timing : Reading sample ∧ ¬sample.effect 1 "重病" := by
  exact ⟨coherent, by change ¬((1 = 1 ∧ "重病" = "痎疟") ∨ (1 = 2 ∧ "重病" = "重病")); decide⟩

theorem limitedTarget : Suwen liverOnly 1 (· = .organ .spleen) ∧
    ¬Pending liverOnly 1 .whole ∧ liverOnly.ill true .liver 1 :=
  ⟨joint_organ_model.1, liver_and_spared_spleen.2.2, liver_example.1⟩

def seasons := Json.array ([Season.spring,.summer,.autumn,.winter].map fun s =>
  let r := response s
  Json.obj [("季", Json.str r.name), ("养", Json.str r.nurture), ("逆伤", Json.str r.organ),
    ("逆变", Json.str r.change), ("后季", Json.str (response s.next).name),
    ("后候", Json.str r.later), ("奉少", Json.str r.lacking),
    ("另见", Json.optional (fun p => Json.str ((response p.1).name ++ p.2)) r.extra)])

def findings : List Finding := [
  { id := "SW02.cycle"
    question := "各季所少是否对应下一季所养，夏逆的两项后果能否并到秋季？"
    evidence := [⟨"SW02", 48, "春三月，此謂發陳。天地俱生，萬物以榮，夜臥早起，廣步於庭，被髮緩形，以使志生，生而勿殺，予而勿奪，賞而勿罰，此春氣之應，養生之道也。逆之則傷肝，夏為寒變，奉長者少。"⟩,
      ⟨"SW02", 49, "夏三月，此謂蕃秀。天地氣交，萬物華實，夜臥早起，無厭於日，使志無怒，使華英成秀，使氣得泄，若所愛在外，此夏氣之應，養長之道也。逆之則傷心，秋為痎瘧，奉收者少，冬至重病。"⟩,
      ⟨"SW02", 50, "秋三月，此謂容平。天氣以急，地氣以明，早臥早起，與雞俱興，使志安寧，以緩秋刑，收斂神氣，使秋氣平，無外其志，使肺氣清，此秋氣之應，養收之道也。逆之則傷肺，冬為飧泄，奉藏者少。"⟩,
      ⟨"SW02", 51, "冬三月，此謂閉藏。水冰地坼，無擾乎陽，早臥晚起，必待日光，使志若伏若匿，若有私意，若已有得，去寒就溫，無泄皮膚，使氣亟奪，此冬氣之應，養藏之道也。逆之則傷腎，春為痿厥，奉生者少。"⟩,
      ⟨"SW02", 53, "逆春氣，則少陽不生，肝氣內變。逆夏氣，則太陽不長，心氣內洞。逆秋氣，則太陰不收，肺氣焦滿。逆冬氣，則少陰不藏，腎氣獨沉。"⟩,
      ⟨"SW02", 54, "夫四時陰陽者，萬物之根本也。所以聖人春夏養陽，秋冬養陰，以從其根，故與萬物沉浮於生長之門。逆其根，則伐其本，壞其真矣。"⟩,
      ⟨"SW02", 55, "逆之則災害生，從之則苛疾不起"⟩]
    premises := ["春夏秋冬逐季推进，冬至重病暂按夏后第二季论，不定具体日期。",
      "逆则按所列时点记相应后候，从则记苛疾不起，二者不作逆推。"]
    result := "四组均与下一季所养相合。夏逆可推出秋痎疟、冬重病，存在秋季无重病而两条均满足的模型。"
    status := .proved
    proofs := [``coherent, ``correspondence, ``delayed, ``summer, ``timing]
    data := seasons },
  { id := "SW02.scope"
    question := "治未病要求防治对象所在之人此刻全身无病吗？"
    evidence := [⟨"SW02", 52, "唯聖人從之，故身無奇病，萬物不失，生氣不竭。"⟩,
      ⟨"SW02", 56, "是故聖人不治已病，治未病。不治已亂，治未亂，此之謂也。夫病已成而後藥之，亂已成而後治之，譬猶渴而穿井，鬥而鑄錐，不亦晚乎！"⟩]
    premises := ["沿用治未病专题的目标读法。",
      "脾未病与全身未病分别核对，肝脾病例只作解释者的反例。"]
    result := "一个肝已病、脾未病且以脾为目标的模型满足篇末对照。类比本身不能推出普遍禁治已病者。"
    status := .refuted
    proofs := [``limitedTarget]
    data := Json.str "已病在肝，未病目标为脾" }]

end MedicalHarness.Studies.SW02

