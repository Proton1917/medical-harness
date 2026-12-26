import MedicalHarness.Unified.OrganModel
import MedicalHarness.Studies.LS08
import MedicalHarness.Studies.LS15
import MedicalHarness.Studies.LS30
import MedicalHarness.Studies.LS74
import MedicalHarness.Studies.SW29
import MedicalHarness.Studies.LSMorePartB
import MedicalHarness.Studies.SWMore21
import MedicalHarness.Studies.SW62
import MedicalHarness.Studies.SWMore62

/-! 五脏功能、所舍与虚实。配属从题名和旧表求解，另检未参与配属的病候。
    原文提及某候、同人同次实见某候、隐藏状态足以发生某候，分开判断。 -/
namespace MedicalHarness.Unified.Spirit
open MedicalHarness.Studies Mechanism OrganModel
open Expansion.Tastes (five)

set_option maxRecDepth 4096

/-- 本神的“藏”与“舍”在本行联结。榮与营仅在所列上下文对应。 -/
def vessel := five "血" "脈" "榮" "氣" "精"
def carrier := five "血" "脉" "营" "气" "精"
def tissue := five "筋" "脉" "肉" "皮" "骨"

def column (i : Site) (name : String) :=
  (SWCore.run SWMore21.columnsRules [⟨.subject,organ i⟩,⟨.context,name⟩]).map (·.label)

set_option maxHeartbeats 1500000 in
theorem inheritance :
    (∀ i j, (Expansion.Tastes.organ i,vessel j,kept j) ∈ LS08.houses ↔ i = j) ∧
    (∀ i, column i "所藏" = [kept i] ∧ column i "所主" = [tissue i]) ∧
    (∀ i, kept i ∈ stores i) ∧
    (∀ i, (stores i).filter (fun s => !(ring.map kept).contains s) =
      five [] [] ["智"] [] ["精"] i) ∧
    (∀ i, carrier i = tissue i ↔ i = 1) ∧
    (∀ i j, carrier i ≠ kept j) := by decide

/-- 题号仅为《调经论》问题顺序，四个具名项可从所藏、所舍任一列取。
    未给“形”预派脏位，也没有使用五句答语。 -/
def topic := five "神" "气" "血" "形" "志"
def offered (q i : Site) : Bool :=
  topic q == "形" || topic q == carrier i || topic q == kept i

def matchAll (f : Site → Site) :=
  (∀ q r, f q = f r → q = r) ∧ ∀ q, offered q (f q) = true

def toOrgan : Site → Site := five 1 3 0 2 4
def toTopic : Site → Site := five 2 0 3 1 4

theorem possibilities :
    (∀ q i, offered q i = true ↔ q = 3 ∨ i = toOrgan q) ∧
    (∀ q, toTopic (toOrgan q) = q) ∧ (∀ i, toOrgan (toTopic i) = i) ∧
    (∀ q r, toOrgan q = toOrgan r ↔ q = r) := by decide

/-- 任意一一指派必须相同，形只在排除其余四脏后落位。 -/
theorem solution (f : Site → Site) : matchAll f ↔ f = toOrgan := by
  obtain ⟨a,b,c,d⟩ := possibilities
  constructor
  · rintro ⟨inj,ok⟩
    funext q
    have fixed := fun r (h : r ≠ 3) => ((a r _).mp (ok r)).resolve_left h
    by_cases h : toTopic (f q) = 3
    · rcases (a q _).mp (ok q) with rfl|e
      · exact (c (f 3)).symm.trans (congrArg toOrgan h)
      · exact e
    · have k := inj _ q ((fixed _ h).trans (c (f q)))
      exact (congrArg toOrgan k.symm).trans (c (f q)) |>.symm
  · rintro rfl
    exact ⟨fun q r => (d q r).mp,fun q => (a q _).mpr (Or.inr rfl)⟩

def exchange (i j k : Site) := if k = i then j else if k = j then i else k

theorem missing_anchor :
    (∀ q : Site, q ≠ 3 →
      (∀ i j, toOrgan (exchange q 3 i) = toOrgan (exchange q 3 j) → i = j) ∧
      (∀ i, i ≠ q → offered i (toOrgan (exchange q 3 i)) = true) ∧
      toOrgan (exchange q 3 3) ≠ toOrgan 3) ∧
    (∀ i, offered 3 i = true) := by decide

/-- 形取同一脏所主。用原调经论答语检验预测，按问题逐一比对。 -/
def stated (q i : Site) := if topic q = "形" then tissue i else topic q
def regulation (i : Site) :=
  (SWCore.run SWMore62.regulationRules [⟨.subject,organ i⟩]).map (·.label)

theorem held_storage :
    (∀ q, regulation (toOrgan q) = ["藏" ++ stated q (toOrgan q)]) ∧
    (∀ i, regulation i = ["藏" ++ kept i] ↔ i = 1 ∨ i = 4) ∧
    (∀ i, regulation i = ["藏" ++ carrier i] ↔ i = 0 ∨ i = 3) ∧
    regulation 2 = ["藏肉"] ∧ carrier 2 = "营" ∧ kept 2 = "意" := by decide

/-- 保留原脏腑经络模型全部条件。两项约束只向每行附加唯一的调经问题。 -/
def extendsRow (l : Ledger) (q : Site) :=
  Aligned l ∧ (∃ f, matchAll f ∧ f q = l.patient)

theorem exact_extension (l : Ledger) (q : Site) :
    extendsRow l q ↔ l = canonical (focus l) ∧ q = toTopic l.body := by
  rw [extendsRow, equations]
  simp only [solution, exists_eq_left]
  constructor
  · rintro ⟨e,h⟩
    have b : l.body = l.patient := congrArg Ledger.body e
    exact ⟨e,(possibilities.2.1 q).symm.trans (congrArg toTopic (h.trans b.symm))⟩
  · rintro ⟨e,rfl⟩
    have b : l.body = l.patient := congrArg Ledger.body e
    exact ⟨e,(possibilities.2.2.1 _).trans b⟩

theorem old_models (l : Ledger) : (∃ q, extendsRow l q) ↔ Aligned l := by
  simp only [exact_extension, equations]
  exact ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨_,h,rfl⟩⟩

theorem each_topic (q : Site) (d : Bool) :
    extendsRow (canonical (toOrgan q,d)) q :=
  (exact_extension _ _).mpr ⟨rfl,(possibilities.2.1 _).symm⟩

/-! 保留《本神》经溲、《调经论》泾溲之别，按原文决定是否另试“支、肢”。
    两篇均只录“则”后的病候。真为实或有余，假为虚或不足。 -/
def early (i : Site) (high : Bool) : List String :=
  if high then five ["怒"] ["笑不休"] ["腹胀","经溲不利"]
       ["喘喝","胸盈","仰息"] ["胀","五脏不安"] i
  else five ["恐"] ["悲"] ["四肢不用","五脏不安"] ["鼻塞不利","少气"] ["厥"] i

def late (q : Site) (high : Bool) : List String :=
  if high then five ["笑不休"] ["喘咳上气"] ["怒"] ["腹胀","泾溲不利"] ["腹胀","飧泄"] q
  else five ["悲"] ["息利少气"] ["恐"] ["四肢不用"] ["厥"] q

theorem old_replies :
    ∀ q b, SWCore.run SW62.rules [⟨.subject,topic q⟩,⟨.degree,if b then "有余" else "不足"⟩]
      = (late q b).map (fun s => ⟨.sign,s⟩) := by decide

/-- 合并四支与四肢沿用旧题。拆气项只按顿号分，不将“喘喝”缩成“喘”。 -/
def version (limb split : Bool) (q : Site) (b : Bool) :=
  if q = 3 ∧ b = false ∧ limb = false then ["四支不用"]
  else if q = 1 ∧ split = true then
    if b then ["喘","咳","上气"] else ["息利","少气"]
  else late q b

def cells := ring.flatMap fun q => [(q,false),(q,true)]
def fullHits := cells.filter fun (q,b) => early (toOrgan q) b == late q b
def partialHits (limb split : Bool) := cells.filter fun (q,b) =>
  (early (toOrgan q) b).any ((version limb split q b).contains ·)

theorem held_signs :
    fullHits = [(0,false),(0,true),(2,false),(2,true),(4,false)] ∧
    (∀ l s, (partialHits l s).length = 6 + l.toNat + s.toNat) ∧
    partialHits true true = [(0,false),(0,true),(1,false),(2,false),(2,true),
      (3,false),(3,true),(4,false)] ∧
    early 4 true ≠ late 4 true ∧ "腹胀" ∈ late 4 true ∧ "腹胀" ∉ early 4 true := by
  decide


/-- 支持指该词在哪几行出现，不作患者的否定证据。 -/
abbrev Table := Site → Bool → List String
def left : Table := fun q b => early (toOrgan q) b
def support (t : Table) (s : String) := cells.filter fun (q,b) => (t q b).contains s
def inventory (l s : Bool) :=
  (cells.flatMap fun (q,b) => left q b ++ version l s q b).eraseDups

def common (l s : Bool) := (inventory l s).filter fun w =>
  support left w == support (version l s) w

set_option maxHeartbeats 1200000 in
theorem menus :
    common false false = ["悲","笑不休","恐","怒","厥"] ∧
    common true false = ["悲","笑不休","恐","怒","四肢不用","厥"] ∧
    common false true = ["悲","笑不休","少气","恐","怒","厥"] ∧
    common true true = ["悲","笑不休","少气","恐","怒","四肢不用","厥"] ∧
    support left "腹胀" = [(3,true)] ∧
    support (version true true) "腹胀" = [(3,true),(4,true)] := by decide

/-- 比较候选词表上每一词的全组回答。任意问题集均有此最大界。 -/
def portable (l s : Bool) (p : String → Prop) :=
  ∀ w, p w → w ∈ inventory l s ∧ ∀ q b, w ∈ left q b ↔ w ∈ version l s q b

theorem support_iff (t : Table) (w : String) (q : Site) (b : Bool) :
    (q,b) ∈ support t w ↔ w ∈ t q b := by
  have h : ∀ i b, (i,b) ∈ cells := by decide
  simp [support,h q b]

theorem maximum (l s : Bool) (p : String → Prop) :
    portable l s p ↔ ∀ w, p w → w ∈ common l s := by
  simp only [portable,common,List.mem_filter,beq_iff_eq]
  constructor
  · intro h w hw
    obtain ⟨m,k⟩ := h w hw
    refine ⟨m,?_⟩
    have e : (fun x : Site × Bool => (left x.1 x.2).contains w) =
        (fun x : Site × Bool => (version l s x.1 x.2).contains w) := by
      funext x
      exact Bool.eq_iff_iff.mpr (by simpa using k x.1 x.2)
    exact congrArg (fun f => cells.filter f) e
  · intro h w hw
    obtain ⟨m,k⟩ := h w hw
    refine ⟨m,fun q b => ?_⟩
    rw [← support_iff, ← support_iff, k]

/-- 将一整组题目的共同正向后果保留到任意联合状态。
    可以同时讨论多项问题，也可逐人逐时点重复使用。 -/
def predicts (t : Table) (d : Site → Bool → Prop) (w : String) :=
  ∃ q b, d q b ∧ w ∈ t q b

theorem all_states (l s : Bool) (w : String) (hw : w ∈ inventory l s) :
    (∀ d, predicts left d w ↔ predicts (version l s) d w) ↔ w ∈ common l s := by
  have one : ∀ (t : Table) i h, predicts t (fun q b => q = i ∧ b = h) w ↔ w ∈ t i h := by
    intro t i h
    exact ⟨fun ⟨_,_,⟨rfl,rfl⟩,k⟩ => k,fun k => ⟨i,h,⟨rfl,rfl⟩,k⟩⟩
  have m := maximum l s (· = w)
  simp only [portable,forall_eq,hw,true_and] at m
  rw [← m]
  constructor
  · intro ok i h
    rw [← one left i h,← one (version l s) i h]
    exact ok _
  · intro ok d
    simp only [predicts,ok]


/-! 反过来，在不知道脏位时，能否仅由共同的病候用词恢复五项配对？
    此处只假设一一配对和虚、实方向，未使用所藏、所舍。 -/
def illuminated (p : String → Prop) (q : Site) :=
  ∃ b w, p w ∧ w ∈ left q b

def compatible (p : String → Prop) (q r : Site) :=
  ∀ b w, p w → (w ∈ left q b ↔ w ∈ version true true r b)

def distinct (f : Site → Site) := ∀ q r, f q = f r → q = r

theorem disjoint_words :
    ∀ q r b, ∀ w ∈ left q b, w ∈ common true true → w ∈ left r b → q = r := by
  rw [menus.2.2.2.1]
  decide

theorem comparison (p : String → Prop) (legal : portable true true p) (q r : Site) :
    compatible p q r ↔ q = r ∨ (¬illuminated p q ∧ ¬illuminated p r) := by
  constructor
  · intro h
    by_cases eq : q = r
    · exact Or.inl eq
    right
    have blocked : ∀ b w, p w → w ∈ left q b → w ∈ left r b → False :=
      fun b w hw a b' => eq (disjoint_words q r b w a ((maximum _ _ p).mp legal w hw) b')
    constructor
    · rintro ⟨b,w,hw,a⟩
      exact blocked b w hw a ((legal w hw).2 r b |>.mpr ((h b w hw).mp a))
    · rintro ⟨b,w,hw,a⟩
      exact blocked b w hw ((h b w hw).mpr (((legal w hw).2 r b).mp a)) a
  · rintro (rfl|⟨x,y⟩) b w hw
    · exact (legal w hw).2 _ _
    · rw [← (legal w hw).2 r b]
      exact ⟨fun k => False.elim (x ⟨b,w,hw,k⟩),fun k => False.elim (y ⟨b,w,hw,k⟩)⟩

/-- 精确界限。两个无声项可以互换，只有一个无声项时可由其余四个补出。 -/
theorem recover_iff (p : String → Prop) (legal : portable true true p) :
    (∀ f : Site → Site, distinct f → (∀ q, compatible p q (f q)) → f = id) ↔
      ∀ q r, ¬illuminated p q → ¬illuminated p r → q = r := by
  simp only [comparison p legal]
  constructor
  · intro h q r x y
    have inj : ∀ i j, distinct (exchange i j) := by unfold distinct; decide
    have e := h (exchange q r) (inj q r) (by
      intro i
      unfold exchange
      split
      · subst i; exact Or.inr ⟨x,y⟩
      split
      · subst i; exact Or.inr ⟨y,x⟩
      · exact Or.inl rfl)
    simpa [exchange] using (congrFun e q).symm
  · intro h f _ k
    funext q
    exact ((k q).elim id (fun ⟨u,v⟩ => h _ _ u v)).symm

/-- 不拆“息利少气”且不合并支肢时，气与形两题可交换。
    两个补证办法各自足够，所得医学词义仍有区别。 -/
theorem alternatives :
    (∀ q, illuminated (· ∈ common false false) q ↔ q ≠ 1 ∧ q ≠ 3) ∧
    (∀ q, illuminated (· ∈ common true false) q ↔ q ≠ 1) ∧
    (∀ q, illuminated (· ∈ common false true) q ↔ q ≠ 3) ∧
    (∀ q, illuminated (· ∈ common true true) q) := by
  obtain ⟨a,b,c,d,_⟩ := menus
  rw [a,b,c,d]
  have obs (l : List String) (q : Site) :
      illuminated (· ∈ l) q ↔ ∃ b, ∃ w ∈ l, w ∈ left q b := Iff.rfl
  simp only [obs]
  decide


theorem selectable :
    ∀ l s, portable true true (· ∈ common l s) := by
  intro l s
  rw [maximum]
  revert l s
  decide

/-! 逐项读回《本神》。把“因”读为一次由任物进至处物的连续活动另作试验。
    阶段号数到哪一步为止，既不计年龄，也不表示各人必经五步。 -/
def operations := (LSMore.spirit.take 10).map fun c => (c.focus,c.result.2)
def progress := (operations.drop 5).map Prod.snd
def namedBy (i : Site) := (operations.map Prod.snd).filter ((stores i).contains ·)

theorem roles :
    operations.take 5 = [("生之来","精"),("两精相搏","神"),("随神往来","魂"),
       ("并精出入","魄"),("所以任物","心")] ∧
    operations.drop 5 = [("心有所忆","意"),("意之所存","志"),("因志存变","思"),
       ("因思远慕","虑"),("因虑处物","智")] ∧
    (∀ i, namedBy i = stores i) ∧
    (∀ i, (stores i).filter (progress.contains ·) =
      five [] [] ["意","智"] [] ["志"] i) := by decide

abbrev Stage := Fin 6
def reached (t : Stage) (j : Site) := j.val < t.val
def initial (p : Site → Prop) := ∀ i j : Site, i.val < j.val → p j → p i

theorem stages_exact (p : Site → Prop) : initial p ↔ ∃ t, p = reached t := by
  classical
  constructor
  · intro h
    have key : ∀ a b c d e : Bool,
        initial (fun j => five a b c d e j = true) →
        ∃ t : Stage, ∀ j, five a b c d e j = true ↔ reached t j := by
      unfold initial reached
      decide
    let f := fun j : Site => decide (p j)
    have back : ∀ j, five (f 0) (f 1) (f 2) (f 3) (f 4) j = true ↔ p j := by
      have recovers : five (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
        funext j
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 :=
          (by decide : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) j
        rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [recovers]
      simp [f]
    obtain ⟨t,e⟩ := key (f 0) (f 1) (f 2) (f 3) (f 4)
      (fun i j lt k => (back i).mpr (h i j lt ((back j).mp k)))
    exact ⟨t,funext fun j => propext ((back j).symm.trans (e j))⟩
  · rintro ⟨t,rfl⟩ i j h k
    exact Nat.lt_trans h k

def named (t : Stage) (i : Site) := (progress.take t.val).filter ((stores i).contains ·)
def whereSeen (t : Stage) (i : Site) := !(named t i).isEmpty

/-- 留原词能再问“智”，只记脏位则已被“意”占据。两次投影分别刻画全部同像。 -/
theorem mind_projections :
    (∀ t u, (∀ i, named t i = named u i) ↔
      min t.val 2 = min u.val 2 ∧ (t.val = 5 ↔ u.val = 5)) ∧
    (∀ t u, (∀ i, whereSeen t i = whereSeen u i) ↔ min t.val 2 = min u.val 2) ∧
    named 5 2 = ["意","智"] ∧ named 4 2 = ["意"] ∧
    (∀ i, named 2 i = named 4 i) := by decide

theorem need_thought (ask : Site → Prop) :
    (∀ t u, (∀ i, named t i = named u i) →
      (∀ j, ask j → (reached t j ↔ reached u j)) → t = u) ↔ ask 2 ∧ ask 3 := by
  constructor
  · intro h
    have force (t u : Stage) (j : Site) (a : ∀ i, named t i = named u i)
        (diff : ∀ k, k ≠ j → (reached t k ↔ reached u k)) (ne : t ≠ u) : ask j := by
      apply Classical.byContradiction
      intro no
      exact ne (h t u a (fun k hk => diff k (fun e => no (e ▸ hk))))
    exact ⟨force 2 3 2 (by decide) (by unfold reached; decide) (by decide),
      force 3 4 3 (by decide) (by unfold reached; decide) (by decide)⟩
  · rintro ⟨a,b⟩ t u h k
    have complete : ∀ t u, (∀ i, named t i = named u i) →
        (reached t 2 ↔ reached u 2) → (reached t 3 ↔ reached u 3) → t = u := by
      unfold reached
      decide
    exact complete t u h (k _ a) (k _ b)


namespace Travel
open Multiplicity.Channels (routes)
open PhaseSynthesis (Controls)

/-- 比对《营气》《二十三难》的正经，保留原表中两处太阴的歧义和督脉支别。
    提问只取有明确五脏名的阴经，不把手心主另算一次心。 -/
def written (y : Bool) (s : Slot) :=
  if !y && s.1 == 2 then "太陰" else
  if !y && s.1 == 0 && s.2 then "心主脈" else original y s

def markers := routes.filterMap fun (y,s) =>
  if y then none else ring.find? fun i => s == seat (some i)

def circuit (f : Site → Site) (a : Site) :=
  [a,f a,f (f a),f (f (f a)),f (f (f (f a))),f (f (f (f (f a))))]

def nutritive : Site → Site := five 3 4 1 2 0
def edge (path : List String) (i j : Site) :=
  (Expansion.Tastes.organ i, Expansion.Tastes.organ j) ∈ path.zip path.tail
def night := LS74.night
def inner := (markers ++ [3]).map Expansion.Tastes.organ

theorem itineraries :
    NJ22.loopPath = routes.map (fun (y,s) => title y s) ++ ["手太阴"] ∧
    LS15.itinerary = routes.map (fun (y,s) => written y s) ++ ["督脈","太陰"] ∧
    markers = [3,2,1,4,0] ∧ markers ++ [3] = circuit nutritive 3 ∧
    night = (circuit Controls 4).map Expansion.Tastes.organ ∧
    (∀ i j, edge inner i j ↔ j = nutritive i) ∧
    (∀ i j, edge night i j ↔ j = Controls i) ∧
    (∀ i, nutritive i ≠ Controls i) := by unfold edge; decide

/-- 三个不同来源可各自给出同一个完整函数。这里的“同”仅及五对脏位。 -/
theorem night_from_relations (f : Site → Site) :
    (∀ i, edge night i (f i)) ↔
      ∀ i, NJ53.overcomes.lookup (organ i) = some (organ (f i)) := by
  rw [no_unseen_edges]
  simp only [itineraries.2.2.2.2.2.2.1]
  exact ⟨fun h => funext h,by rintro rfl i; rfl⟩

/-- 同一脏的“下一脏”若要求两路共用任何一个读数，读数只能恒定。
    证明对任意目标类型有效，不要求映到五行或预设数值。 -/
theorem collapsed {A : Type} (v : Site → A) :
    (∀ i, v (nutritive i) = v (Controls i)) ↔ ∀ i j, v i = v j := by
  constructor
  · intro h
    have a : v 3 = v 2 := h 0
    have b : v 4 = v 3 := h 1
    have c : v 1 = v 4 := h 2
    have d : v 2 = v 0 := h 3
    have all : ∀ i, v i = v 0 := by
      intro i
      rcases Cycles.five i with rfl|rfl|rfl|rfl|rfl
      · rfl
      · exact c.trans (b.trans (a.trans d))
      · exact d
      · exact a.trans d
      · exact b.trans (a.trans d)
    exact fun i j => (all i).trans (all j).symm
  · exact fun h _ => h _ _

def step (guard : Bool) := if guard then Controls else nutritive
def walk (guard : Bool) (a : Site) : Nat → Site
  | 0 => a
  | n+1 => step guard (walk guard a n)

theorem periodic (g : Bool) (a : Site) (n : Nat) : walk g a (n + 5) = walk g a n := by
  have k : ∀ b i, step b (step b (step b (step b (step b i)))) = i := by decide
  exact k _ _

def legal (g : Bool) (x : Nat → Site) :=
  ∀ n, edge (if g then night else inner) (x n) (x (n+1))

/-- 只读相继两个五脏标记即恢复路别与初位，给出全程的反向扩充。 -/
theorem all_walks (g : Bool) (x : Nat → Site) :
    legal g x ↔ x = walk g (x 0) := by
  have route : ∀ i j, edge (if g then night else inner) i j ↔ j = step g i := by
    cases g
    · exact itineraries.2.2.2.2.2.1
    · exact itineraries.2.2.2.2.2.2.1
  simp only [legal,route]
  constructor
  · intro h
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [h,ih,walk]
  · intro e n
    exact (congrFun e (n+1)).trans (congrArg (step g) (congrFun e n).symm)

theorem distinguish :
    (∀ g h i j, (walk g i 0, walk g i 1) = (walk h j 0, walk h j 1) ↔ g = h ∧ i = j) ∧
    (∀ g i, walk g i 0 = walk (!g) i 0 ∧ walk g i 1 ≠ walk (!g) i 1) ∧
    (∀ g i, (circuit (step g) i).take 5 ⊆ ring ∧ ring ⊆ (circuit (step g) i).take 5) := by
  decide

/-- 若中间漏读，间距按所访五脏标记数，不能直接换成时刻。 -/
theorem sampled (n : Nat) (i : Site) :
    walk true i n = walk false i n ↔ n % 5 = 0 ∨
      (n % 5 = 2 ∧ (i = 1 ∨ i = 4)) ∨ (n % 5 = 3 ∧ (i = 0 ∨ i = 3)) := by
  have mod (g : Bool) (k : Nat) : walk g i k = walk g i (k % 5) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases h : k < 5
      · rw [Nat.mod_eq_of_lt h]
      · have e : k = (k-5)+5 := by omega
        exact (congrArg (walk g i) e).trans ((periodic _ _ _).trans
          ((ih (k-5) (by omega)).trans (congrArg (walk g i) (by omega))))
  rw [mod true n,mod false n]
  have all : ∀ k i : Site, walk true i k.val = walk false i k.val ↔ k.val = 0 ∨
      (k.val = 2 ∧ (i = 1 ∨ i = 4)) ∨ (k.val = 3 ∧ (i = 0 ∨ i = 3)) := by decide
  exact all ⟨n % 5,by omega⟩ i

end Travel


/-! 三十二难心肺血气与三十难清浊。初始词与输出经路在原表内核对。
    允许将问题缩到行于脉中或脉外，不要求“为”在任意上下文可反向替换。 -/
open NJCore (applyTable)
def chest (outer : Bool) := applyTable NJ30.chest [organ (if outer then 3 else 1)]
def stream (outer : Bool) := applyTable NJ30.flow [if outer then "浊" else "清"]

theorem circulation :
    (∀ b, chest b = [if b then "气" else "血", if b then "卫" else "营","膈上"]) ∧
    (∀ b, stream b = [if b then "卫" else "营", if b then "脉外" else "脉中"]) ∧
    (∀ b c, (chest b)[1]? = (stream c)[0]? ↔ b = c) ∧
    (∀ b c, (chest b)[2]? = (chest c)[2]?) ∧
    (∀ b c, (stream b)[1]? = (stream c)[1]? ↔ b = c) := by decide

/-- 保留五句“舍”所需且足够的分辨率，与代码取什么类型无关。 -/
theorem houses_iff {A : Type} (code : Site → A) :
    (∃ read : A → String, ∀ i, read (code i) = kept i) ↔
      ∀ i j, code i = code j → i = j := by
  classical
  constructor
  · rintro ⟨read,ok⟩ i j e
    have inj : ∀ i j, kept i = kept j → i = j := by decide
    exact inj _ _ ((ok i).symm.trans ((congrArg read e).trans (ok j)))
  · intro inj
    refine ⟨fun x => if h : ∃ i, code i = x then kept (Classical.choose h) else "",?_⟩
    intro i
    dsimp
    have h : ∃ j, code j = code i := ⟨i,rfl⟩
    rw [dif_pos h]
    exact congrArg kept (inj _ _ (Classical.choose_spec h))

theorem blood_cannot_replace {A : Type} (code : String → A) (identify : code "血" = code "营") :
    ¬∃ read : A → String, ∀ i, read (code (carrier i)) = kept i := by
  intro h
  exact (by decide : (0 : Site) ≠ 2) ((houses_iff (fun i => code (carrier i))).mp h 0 2 identify)

def pairedName (s : String) := if s == "血" then "营" else if s == "气" then "卫" else s

/-- 把血、气都投到营、卫后，补证只须且必须能区分肝脾。
    例如《宣明五气》所主是否为肉。不能把同字的“气”推广到全部语境。 -/
theorem repair {A : Type} (side : Site → A) :
    (∃ read : String × A → String, ∀ i, read (pairedName (carrier i),side i) = kept i)
      ↔ side 0 ≠ side 2 := by
  rw [houses_iff (fun i => (pairedName (carrier i),side i))]
  have hit : ∀ i j, pairedName (carrier i) = pairedName (carrier j) ↔
      i = j ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by decide
  constructor
  · intro h e
    exact (by decide : (0 : Site) ≠ 2) (h 0 2 (Prod.ext rfl e))
  · intro h i j e
    rcases (hit i j).mp (congrArg Prod.fst e) with k|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact k
    · exact False.elim (h (congrArg Prod.snd e))
    · exact False.elim (h (congrArg Prod.snd e.symm))


theorem tissue_question :
    ∃ read : String × Bool → String, ∀ i,
      read (pairedName (carrier i),decide (tissue i = "肉")) = kept i :=
  (repair (fun i => decide (tissue i = "肉"))).mpr (by decide)

/-! 生成次序。各自的“相搏”有两个输入。只在开关打开时，
    才要求另一句的输出与其中一个输入是同一次事件。
    严格先后是研究试设，不能从“谓之”两个字直接取得。 -/
def birth (first second sameEssence sameSpirit : Prop) :=
  ∃ (e g : Nat) (es gs : Bool → Nat),
    (first → ∀ i, es i < g) ∧ (second → ∀ i, gs i < e) ∧
    (sameEssence → ∃ i, es i = e) ∧ (sameSpirit → ∃ i, gs i = g)

theorem birth_exact (a b c d : Prop) : birth a b c d ↔ ¬(a ∧ b ∧ c ∧ d) := by
  constructor
  · rintro ⟨e,g,es,gs,h,k,u,v⟩ ⟨ha,hb,hc,hd⟩
    obtain ⟨i,ei⟩ := u hc
    obtain ⟨j,gj⟩ := v hd
    have := h ha i
    have := k hb j
    omega
  · intro h
    by_cases ha : a
    · by_cases hb : b
      · by_cases hc : c
        · have hd : ¬d := fun x => h ⟨ha,hb,hc,x⟩
          exact ⟨1,2,fun _ => 1,fun _ => 0,by simp [hd]⟩
        · exact ⟨2,1,fun _ => 0,fun _ => 1,by simp [hc]⟩
      · exact ⟨0,1,fun _ => 0,fun _ => 1,by simp [hb]⟩
    · exact ⟨1,0,fun _ => 1,fun _ => 0,by simp [ha]⟩

/-- 一个单向接法。两神在前，所得之精为另一句两精之一。
    另一个精的时点独立。血气和、营卫通、五脏成、神舍心、魂魄具，各在成人前。
    不要求五者内部全序，也不把身生、成人、神初生定为同刻。 -/
def development (a b other body marrow : Nat) (ready : Site → Nat) (person e g : Nat) :=
  a < e ∧ b < e ∧ e < body ∧ e < marrow ∧ e < g ∧ other < g ∧
  g ≤ ready 3 ∧ ∀ i, ready i < person

theorem development_image (a b other body marrow : Nat) (r : Site → Nat) (n : Nat) :
    (∃ e g, development a b other body marrow r n e g) ↔
    max a b + 1 < min body marrow ∧ max (max a b + 1) other < r 3 ∧
    ∀ i, r i < n := by
  constructor
  · rintro ⟨e,g,ha,hb,hc,hd,he,hf,hg,h⟩
    exact ⟨by omega,by omega,h⟩
  · rintro ⟨u,v,w⟩
    exact ⟨max a b + 1,max (max a b + 1) other + 1,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,w⟩

theorem varied_birth :
    development 0 1 1 6 4 (fun _ => 6) 7 2 3 ∧
    development 0 1 1 6 4 (fun _ => 6) 7 3 5 := by unfold development; decide

/-- 《营卫生会》《决气》《邪客》《痈疽》的一种合读。限转化顺行且血和、溢、皆盈的段落。
    中焦受气、取汁、上注、化血、孙脉满、络脉盈、乃注经脉。 -/
def passage (m juice lung blood sun network main : Nat) :=
  m < juice ∧ juice < lung ∧ lung < blood ∧ blood ≤ sun ∧ sun < network ∧ network < main

theorem passage_image (m b k : Nat) :
    (∃ j l s r, passage m j l b s r k) ↔ m + 3 ≤ b ∧ b + 2 ≤ k := by
  constructor
  · rintro ⟨j,l,s,r,h⟩
    unfold passage at h
    omega
  · intro h
    exact ⟨m+1,m+2,b,b+1,by unfold passage; omega⟩

theorem preserving_order (m b k : Nat) (a : m < b) (c : b < k) :
    ∃ j l s r, passage (m*3) j l (b*3) s r (k*3) :=
  (passage_image _ _ _).mpr (by omega)

/-- 同为“注”不能略去所注与前后。只用两段时序和一次事件同一的试设。 -/
theorem two_entries (before after sameEvent : Prop) :
    (∃ l b k : Nat, (before → l < b) ∧ (after → b ≤ k) ∧ (sameEvent → l = k)) ↔
      ¬(before ∧ after ∧ sameEvent) := by
  constructor
  · rintro ⟨l,b,k,f,g,h⟩ ⟨u,v,w⟩
    have := f u
    have := g v
    have := h w
    omega
  · intro h
    by_cases a : before
    · by_cases b : after
      · have c : ¬sameEvent := fun e => h ⟨a,b,e⟩
        exact ⟨0,1,2,by simp [c]⟩
      · exact ⟨0,1,0,by simp [b]⟩
    · exact ⟨0,0,0,by simp [a]⟩

/-- 仅在两篇同指卫气、同一脉内外界限并把“稽留”落实到卫气本身时试用。
    输入索引包含人、病程、部位和时点。 -/
def occupy {I : Type} (excluded detained inside : I → Prop) :=
  (∀ i, excluded i → ¬inside i) ∧ (∀ i, detained i → inside i)

theorem guard_scope {I : Type} (excluded detained : I → Prop) :
    (∃ inside, occupy excluded detained inside) ↔ ∀ i, detained i → ¬excluded i := by
  constructor
  · rintro ⟨x,a,b⟩ i hit h
    exact a i h (b i hit)
  · intro h
    exact ⟨detained,fun i e d => h i d e,fun _ => id⟩

theorem sick_and_well :
    (∃ inside, occupy (fun i : Bool => i = false) (· = true) inside) ∧
    ¬(∃ inside, occupy (fun _ : Bool => True) (· = true) inside) := by
  simp only [guard_scope]
  decide


namespace Observation
abbrev Signs := String → Prop

/-- “要求”只表示给定解释足以推出。未知和额外表现都不据此删去。 -/
def permits (required yes no seen : Signs) :=
  (∀ w, required w → seen w) ∧ (∀ w, yes w → seen w) ∧ (∀ w, no w → ¬seen w)

theorem compatible_iff (r y n : Signs) :
    (∃ seen, permits r y n seen) ↔ ∀ w, n w → ¬(r w ∨ y w) := by
  constructor
  · rintro ⟨o,a,b,c⟩ w h k
    exact c w h (k.elim (a w) (b w))
  · intro h
    exact ⟨fun w => r w ∨ y w,fun _ => Or.inl,fun _ => Or.inr,h⟩

theorem no_denials (r y : Signs) : ∃ seen, permits r y (fun _ => False) seen :=
  (compatible_iff _ _ _).mpr (fun _ h => h.elim)

/-- 准许追问明确否证时，能保持所有相容性问题等价于逐词保持必然后果。 -/
theorem tests (r r' : Signs) :
    (∀ y n, (∃ seen, permits r y n seen) ↔ ∃ seen, permits r' y n seen) ↔ r = r' := by
  constructor
  · intro h
    funext w
    have k := h (fun _ => False) (· = w)
    simp only [compatible_iff,forall_eq,or_false] at k
    apply propext
    exact ⟨fun a => Classical.byContradiction (fun b => k.mpr b a),
      fun b => Classical.byContradiction (fun a => k.mp a b)⟩
  · rintro rfl _ _
    rfl

/-- 《决气》列出的五个主语及每个主语下的原词。六名中的脉没有新增一条脱候。 -/
def profiles : List (String × List String) :=
  [("精",["耳聾"]),("氣",["目不明"]),("津",["腠理開","汗大泄"]),
   ("液",["骨屬屈伸不利","色夭","腦髓消","脛痠","耳數鳴"]),
   ("血",["色白","夭然不澤","其脈空虛"])]

theorem anchors :
    profiles.map Prod.fst = LS30.six.take 5 ∧ profiles.map Prod.fst = LS30.losses.map Prod.fst ∧
    (∀ pair ∈ LS30.losses, ∀ r ∈ profiles, pair.2 ∈ r.2 ↔ pair.1 = r.1) ∧
    (∀ a ∈ profiles, ∀ b ∈ profiles, ∀ w ∈ a.2, w ∈ b.2 → a.1 = b.1) ∧
    (profiles.map Prod.snd).flatten.length = 12 ∧
    "脈" ∉ profiles.map Prod.fst := by decide

def consequences (d : Signs) (w : String) :=
  ∃ r ∈ profiles, d r.1 ∧ w ∈ r.2

theorem diagnostic_word (d : Signs) (key : String × String) (h : key ∈ LS30.losses) :
    consequences d key.2 ↔ d key.1 := by
  have k := anchors.2.2.1 key h
  constructor
  · rintro ⟨r,hr,e,j⟩
    exact ((k r hr).mp j).symm ▸ e
  · intro a
    have m : key.1 ∈ profiles.map Prod.fst :=
      anchors.2.1.symm ▸ List.mem_map_of_mem h
    obtain ⟨r,hr,e⟩ := List.mem_map.mp m
    exact ⟨r,hr,e.symm ▸ a,(k r hr).mpr e.symm⟩

/-- 只反推强制写出的记录，允许多脱同时作为前件。对实见者没有用逆命题。 -/
theorem consequences_exact (d e : Signs) :
    consequences d = consequences e ↔ ∀ z ∈ LS30.six.take 5, d z ↔ e z := by
  constructor
  · intro h z hz
    rw [← anchors.1,anchors.2.1] at hz
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
    rw [← diagnostic_word d k hk,← diagnostic_word e k hk,h]
  · intro h
    funext w
    apply propext
    have active (r : String × List String) (hr : r ∈ profiles) : d r.1 ↔ e r.1 := by
      apply h
      rw [← anchors.1]
      exact List.mem_map_of_mem hr
    exact ⟨fun ⟨r,k,a,b⟩ => ⟨r,k,(active r k).mp a,b⟩,
      fun ⟨r,k,a,b⟩ => ⟨r,k,(active r k).mpr a,b⟩⟩

/-- 同次热境。取《刺节真邪》所列一组表现，逐项保留。 -/
def heat := ["人氣在外","皮膚緩","腠理開","血氣減","汗大泄","皮淖澤"]
def sweat (jin : Bool) (w : String) := w ∈ heat ∨
  consequences (fun z => jin = true ∧ z = "津") w

theorem same_heat (jin : Bool) : sweat jin = (· ∈ heat) := by
  have sub : ∀ r ∈ profiles, r.1 = "津" → r.2 ⊆ heat := by decide
  funext w
  exact propext ⟨fun h => h.elim id (fun ⟨r,k,⟨_,e⟩,m⟩ => sub r k e m), Or.inl⟩

theorem hidden_loss :
    sweat true = sweat false ∧
    (∀ j, permits (sweat j) (· ∈ heat) (fun _ => False) (· ∈ heat)) ∧
    (∀ y n, (∃ seen, permits (sweat true) y n seen) ↔
      ∃ seen, permits (sweat false) y n seen) := by
  simp [same_heat,permits]

theorem cold_contrast (d y n seen : Signs)
    (h : permits (consequences d) y n seen) (dry : n "汗大泄") : ¬d "津" :=
  fun k => h.2.2 _ dry (h.1 _ ((diagnostic_word d ("津","汗大泄") (by decide)).mpr k))

/-- 同一“四肢不用”。保留受病与运化失常的联合前件，用《太阴阳明论》旧表取候。
    “五脏不安”这里只核原词的有无，未定义临床测法。 -/
def transfer (s t : Bool) :=
  (SWCore.run SW29.rules ((if s then [⟨.context,"脾病"⟩] else []) ++
    (if t then [⟨.context,"不能为胃行津液"⟩] else []))).map (·.label)

theorem weakness :
    (∀ s t, transfer s t = if s && t then ["四肢不用"] else []) ∧
    transfer true true = late 3 false ∧
    early (toOrgan 3) false = ["四肢不用","五脏不安"] ∧
    permits (· ∈ transfer true true) (· = "四肢不用") (· = "五脏不安") (· = "四肢不用") ∧
    ¬(∃ seen, permits (· ∈ early (toOrgan 3) false)
      (· = "四肢不用") (· = "五脏不安") seen) := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · rw [show transfer true true = ["四肢不用"] by decide]
    simp [permits]
  · rintro ⟨_,h⟩
    exact h.2.2 _ rfl (h.1 _ (by decide))

end Observation

/-- 从两篇的词及各自的虚实方向选补问，不使用任一配属。
    前篇按脏号、后篇按题号，各自只出现一次且方向相同的词都保留。 -/
def independent (l s : Bool) :=
  (cells.flatMap fun (q,b) => version l s q b).eraseDups.filter fun w =>
    (support early w).length == 1 &&
    (support early w).map Prod.snd == (support (version l s) w).map Prod.snd

set_option maxHeartbeats 1200000 in
theorem unbiased :
    ∀ l s, independent l s = common l s := by decide

/-- 从脏号出发，直接检验待定指派。两项读法均不取时，气、形可换。
    取其中任何一项即有唯一解。成立范围只及这两表的指定词。 -/
def align (l s : Bool) (f : Site → Site) :=
  ∀ q b w, w ∈ independent l s → (w ∈ early (f q) b ↔ w ∈ version l s q b)

theorem recover_direct (l s : Bool) :
    (∀ f : Site → Site, distinct f → align l s f → f = toOrgan) ↔
    l = true ∨ s = true := by
  let p := fun w => w ∈ common l s
  have ready : ∀ b w q, p w → (w ∈ version true true q b ↔ w ∈ version l s q b) := by
    intro b w q h
    have here := (maximum l s p).mpr (fun _ hw => hw)
    exact (((selectable l s) w h).2 q b).symm.trans ((here w h).2 q b)
  constructor
  · intro h
    cases l <;> cases s <;> first | exact Or.inl rfl | exact Or.inr rfl | skip
    let g := fun i => toOrgan (exchange 1 3 i)
    have z : distinct g := by unfold distinct g; decide
    have y : align false false g := by
      unfold align
      rw [unbiased,menus.1]
      unfold g
      decide
    exact False.elim ((by decide : toOrgan (exchange 1 3 1) ≠ toOrgan 1) (congrFun (h g z y) 1))
  · intro accepted f inj k
    have cover : ∀ q r, ¬illuminated p q → ¬illuminated p r → q = r := by
      unfold p
      obtain ⟨_,a,b,c⟩ := alternatives
      cases l <;> cases s
      · simp at accepted
      · simp only [b]; decide
      · simp only [a]; decide
      · exact fun q _ h => False.elim (h (c q))
    let g := fun q => toTopic (f q)
    have gi : distinct g := by
      intro i j e
      have v := congrArg toOrgan e
      simp only [g,possibilities.2.2.1] at v
      exact inj _ _ v
    have ok : ∀ q, compatible p (g q) q := by
      intro q b w hw
      have e := k q b w ((unbiased l s).symm ▸ hw)
      simp only [left,g,possibilities.2.2.1]
      exact e.trans (ready b w q hw).symm
    have eq := (recover_iff p (selectable l s)).mpr cover g gi (fun q => by
      rcases (comparison p (selectable l s) _ _).mp (ok q) with u|⟨u,v⟩
      · exact (comparison p (selectable l s) _ _).mpr (Or.inl u.symm)
      · exact (comparison p (selectable l s) _ _).mpr (Or.inr ⟨v,u⟩))
    funext q
    exact (possibilities.2.2.1 (f q)).symm.trans (congrArg toOrgan (congrFun eq q))

end MedicalHarness.Unified.Spirit
