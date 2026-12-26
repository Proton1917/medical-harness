import MedicalHarness.Studies.BCMoreCore

/-! 同一主体、同一条件下检查可否替代。这里的“可推出”只针对所给释读模型。 -/
namespace MedicalHarness.Studies.BCMore
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Evidence
open MedicalHarness.Studies.BCCore

def words (t : String) : List Claim :=
  BC346.allRows.flatMap fun d => d.claims.filter fun q =>
    q.kind == .effect && q.verb.isEmpty && q.term == t

def replacement (q : Claim) (v : String) : Claim := {q with term := v}

def lost (a b : String) : List Claim :=
  let ys := words b
  (words a).filter (fun q => !(ys.contains (replacement q b)))

def frequency (a b : String) : Json :=
  let xs := words a
  let ys := lost a b
  .obj [("source",.str a),("target",.str b),("occurrences",.num xs.length),
    ("unassigned",.num (xs.countP (·.scope == .context))),
    ("withoutTarget", .num ys.length), ("examples", .array (ys.map encode))]

/-- 缺目标时，用本条明文构造满足全部原判读的反例。 -/
def Substitute (rs : List Drug) (a b : String) :=
  ∀ m, Fits rs m → ∀ q, q.kind = .effect → q.verb = "" → q.term = a →
    m q → m (replacement q b)

theorem distinguish (rs : List Drug) (q : Claim) (b : String)
    (src : has rs q = true) (k : q.kind = .effect) (v : q.verb = "")
    (miss : has rs (replacement q b) = false) : ¬Substitute rs q.term b := by
  obtain ⟨m,hm,hno⟩ := (blocked rs _ miss).2
  exact fun h => h m hm q k v rfl (entails _ _ src m hm) |> hno

def comparisonRows := [BC001.rows[0], BC090.rows[0], BC111.rows[8]]
def light : Claim := ⟨1,.main,"菖蒲",.effect,"久服","","輕身"⟩
def ageless : Claim := ⟨90,.main,"丹砂",.effect,"久服","","不老"⟩
def endure : Claim := ⟨119,.main,"蜜蠟",.effect,"","","耐老"⟩

theorem coexist : ∃ m, Fits comparisonRows m ∧ m light ∧ m ageless ∧ m endure :=
  ⟨_, BCCore.compatible comparisonRows, (has_iff _ _).mp (by decide),
    (has_iff _ _).mp (by decide), (has_iff _ _).mp (by decide)⟩

theorem sixDirections :
    ¬Substitute comparisonRows "輕身" "不老" ∧
    ¬Substitute comparisonRows "輕身" "耐老" ∧
    ¬Substitute comparisonRows "不老" "輕身" ∧
    ¬Substitute comparisonRows "不老" "耐老" ∧
    ¬Substitute comparisonRows "耐老" "輕身" ∧
    ¬Substitute comparisonRows "耐老" "不老" :=
  ⟨distinguish _ light _ (by decide) rfl rfl (by decide),
   distinguish _ light _ (by decide) rfl rfl (by decide),
   distinguish _ ageless _ (by decide) rfl rfl (by decide),
   distinguish _ ageless _ (by decide) rfl rfl (by decide),
   distinguish _ endure _ (by decide) rfl rfl (by decide),
   distinguish _ endure _ (by decide) rfl rfl (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4800000 in
/-- 加回另外 362 个主条后仍要重查缺项。只在三个条目的子表上缺失，
本身不能保证扩充后的反例仍成立。 -/
theorem wholeCatalogue :
    ¬Substitute BC346.allRows "輕身" "不老" ∧
    ¬Substitute BC346.allRows "輕身" "耐老" ∧
    ¬Substitute BC346.allRows "不老" "輕身" ∧
    ¬Substitute BC346.allRows "不老" "耐老" ∧
    ¬Substitute BC346.allRows "耐老" "輕身" ∧
    ¬Substitute BC346.allRows "耐老" "不老" :=
  ⟨distinguish _ light _ (by decide) rfl rfl (by decide),
   distinguish _ light _ (by decide) rfl rfl (by decide),
   distinguish _ ageless _ (by decide) rfl rfl (by decide),
   distinguish _ ageless _ (by decide) rfl rfl (by decide),
   distinguish _ endure _ (by decide) rfl rfl (by decide),
   distinguish _ endure _ (by decide) rfl rfl (by decide)⟩

def directions := [("輕身","不老"),("輕身","耐老"),("不老","輕身"),
                   ("不老","耐老"),("耐老","輕身"),("耐老","不老")]

#guard (["輕身","不老","耐老"].map fun w => (words w).length) == [137,42,27]
#guard (directions.map fun (a,b) => (lost a b).length) == [102,111,7,42,1,27]

/-- 只对完整功效项作试分读，保留原条、主体与条件。这里的次序是词序。 -/
def middle (q : Claim) := {q with verb := "補", term := "中"}
def qi (q : Claim) := {q with verb := "益", term := "氣"}

def unpack (split : Bool) (q : Claim) : List Claim :=
  if split && q.kind == .effect && q.verb.isEmpty then
    if q.term == "補中益氣" then [middle q, qi q]
    else if q.term == "益氣補中" then [qi q, middle q]
    else [q]
  else [q]

def ordered (d : Drug) (text : String) : Claim :=
  ⟨d.number,.main,d.main.name,.effect,"","",text⟩

theorem readWhole (q : Claim) : unpack false q = [q] := by simp [unpack]

theorem differentOrder (d : Drug) :
    let a := unpack true (ordered d "補中益氣")
    let b := unpack true (ordered d "益氣補中")
    a.Perm b ∧ a ≠ b := by
  intro a b
  constructor
  · exact List.Perm.swap _ _ []
  · intro h
    have e := congrArg (fun xs : List Claim => xs.head?.map Claim.verb) h
    exact (by decide : (some "補" : Option String) ≠ some "益") e

theorem splitScope (q : Claim) (x : Claim) (h : x ∈ unpack true q) :
    x.number = q.number ∧ x.scope = q.scope ∧ x.subject = q.subject ∧
    x.kind = q.kind ∧ x.guardText = q.guardText := by
  unfold unpack at h
  split at h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [middle, qi]
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp [middle, qi]
      · simp only [List.mem_singleton] at h
        subst x
        simp
  · simp only [List.mem_singleton] at h
    subst x
    simp

def together := BC011.rows[14]
def forward := BC011.rows[15]
def reverse := BC111.rows[6]
def seed : Claim := ⟨215,.added,"麻子",.effect,"","","補中益氣"⟩
def bothTerms (d : Drug) := ordered d "補中益氣"

theorem attested :
    has [forward] (bothTerms forward) = true ∧
    has [reverse] (ordered reverse "益氣補中") = true ∧
    has BC201.rows seed = true := by decide

theorem noJoining :
    has [together] (middle (bothTerms together)) = true ∧
    has [together] (qi (bothTerms together)) = true ∧
    has [together] (bothTerms together) = false ∧
    has [together] (ordered together "益氣補中") = false := by decide

theorem noSplitting :
    has [forward] (middle (bothTerms forward)) = false ∧
    has [forward] (qi (bothTerms forward)) = false ∧
    has BC201.rows (ordered BC201.rows[14] "補中益氣") = false := by decide

#guard (words "補中益氣").map Claim.number == [26,27,64,113,135,142,144,215]
#guard (words "益氣補中").map Claim.number == [117,214]

def orderData (q : Claim) : Json :=
  .obj [("whole", encode q), ("parts", .array ((unpack true q).map encode))]

def lexical : List Finding := [
  { id := "BC001.longevity"
    question := "轻身、不老、耐老能否在相同主体和条件下互换？"
    evidence := [⟨"BC001",43,"久服輕身，不忘，不迷惑，延年。"⟩,
      ⟨"BC090",310,"久服通神明，不老，能化為汞。"⟩,
      ⟨"BC111",397,"補中，續絕傷，金瘡，益氣，不饑，耐老。"⟩]
    premises := ["从旧表逐个取完整功效词，主体、部位、状态、条件必须相同。未细分归属仍按原段计算，不转给主药。",
      "检验的是无额外释义时能否推出另一项。词频和同现都不单独提供词义依据。"]
    status := .refuted
    result := "菖蒲、丹砂、蜜蜡分别给出轻身、不老、耐老的对照，六个方向均不能无条件替换。旧表整项分别出现 137、42、27 次，前两者含 2、1 次未细分归属。耐老有 26 次同见轻身，蜜蜡仍是缺项反例。"
    proofs := [``coexist, ``distinguish, ``sixDirections, ``wholeCatalogue, ``BCCore.blocked, ``BCCore.entails]
    data := .array (directions.map fun (a,b) => frequency a b) },
  { id := "BC011.order"
    question := "补中益气与益气补中在什么假设下才有相同组成？"
    evidence := [⟨"BC011",115,"補中，增志，益氣"⟩, ⟨"BC011",118,"補中益氣"⟩,
      ⟨"BC111",391,"益氣補中"⟩, ⟨"BC201",684,"主益氣補中"⟩,
      ⟨"BC201",687,"麻子，味甘，平，無毒。主補中益氣。"⟩]
    premises := ["基准读法保留连写整词。试分读仅在功效整项匹配时启用，把补中、益气各作一项，保留主体和限定。",
      "另允许忽略语序时，只比较两项组成，不据此认定整词同义。文中语序也不推出作用的时间先后。"]
    status := .proved
    result := "连写两式各有 8、2 项。试分读后，两项组成相同而次序不同。第 25 条两项之间有增志，不能由同现推出任一连写词。第 215 条的补中益气仍在麻子下。"
    proofs := [``attested, ``readWhole, ``differentOrder, ``splitScope, ``noJoining, ``noSplitting]
    data := .rows ((words "補中益氣" ++ words "益氣補中").map orderData) }]

end MedicalHarness.Studies.BCMore
