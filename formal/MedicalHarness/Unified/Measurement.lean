import MedicalHarness.Studies.X15
import MedicalHarness.Studies.X19
import MedicalHarness.Studies.LS11
import MedicalHarness.Studies.NJ78
import MedicalHarness.Studies.SWMore62
import MedicalHarness.Studies.LSMorePartB

/-! 计量、同名经脉与处置记录。沿用原研究表，比较可恢复的问题。 -/
namespace MedicalHarness.Unified.Measurement
open MedicalHarness.Studies

/-- 不看经名和出处，只问每个读数本身。每种读法须在三篇都给同一答案。 -/
def concordant {A : Type} (q : String → A) (alt : Bool) :=
  ∀ r ∈ X19.compare alt, q r.2.1 = q r.2.2.1 ∧ q r.2.1 = q r.2.2.2

theorem amount_iff {A : Type} (q : String → A) (alt : Bool) :
    concordant q alt ↔ q "多血少气" = q "少血多气" := by
  unfold concordant
  rw [(X19.from_tables alt).2.2.2.2.2]
  cases alt <;> simp [X19.expected, eq_comm]

def observed (s : String) :=
  s = "多血少气" ∨ s = "少血多气" ∨ s = "多血多气"

/-- 对所有不带经名的读数问题，是否二者皆多给出最细共同划分。 -/
theorem finest_amount {A : Type} (q : String → A) :
    (∀ alt, concordant q alt) ↔
    ∃ f : Bool → A, ∀ s, observed s → q s = f (s == "多血多气") := by
  constructor
  · intro h
    refine ⟨fun b => if b then q "多血多气" else q "少血多气", ?_⟩
    rintro s (rfl | rfl | rfl)
    · exact (amount_iff q false).mp (h false)
    · rfl
    · rfl
  · rintro ⟨f,h⟩ alt
    exact (amount_iff q alt).mpr
      ((h _ (.inl rfl)).trans (h _ (.inr (.inl rfl))).symm)

theorem robust_names (keep : String → Prop) :
    (∀ alt, X19.common (X19.compare alt) keep) ↔
    ¬keep "厥阴" ∧ ¬keep "太阴" ∧ ¬keep "少阴" := by
  simp [X19.subset_iff]
  exact fun h k _ => ⟨h,k⟩

/-- 两个独立读数与一个对齐前提。任意一个开关关闭均可补全。 -/
theorem alignment_core {A : Type} (a b : A) (ha hb align : Prop) :
    (∃ x y : A, (ha → x = a) ∧ (hb → y = b) ∧ (align → x = y)) ↔
    (ha → hb → align → a = b) := by
  constructor
  · rintro ⟨x,y,h,k,e⟩ u v w
    exact (h u).symm.trans ((e w).trans (k v))
  · intro h
    by_cases u : ha
    · by_cases v : hb
      · exact ⟨a,b,fun _ => rfl,fun _ => rfl,h u v⟩
      · exact ⟨a,a,fun _ => rfl,fun hv => (v hv).elim,fun _ => rfl⟩
    · exact ⟨b,b,fun hu => (u hu).elim,fun _ => rfl,fun _ => rfl⟩

/-- 在一个固定量纲、统一格距下，每项用下界与可增加量表示。 -/
abbrev Band := Nat × Nat
def inside (b : Band) (x : Nat) := b.1 ≤ x ∧ x ≤ b.1 + b.2

def combine (a b : Band) : Band := (a.1+b.1,a.2+b.2)
def totalBand (xs : List Band) := xs.foldr combine (0,0)

theorem split_iff (a b : Band) (n : Nat) :
    inside (combine a b) n ↔ ∃ x y, inside a x ∧ inside b y ∧ x+y = n := by
  simp only [inside, combine]
  constructor
  · intro h
    refine ⟨min (a.1+a.2) (n-b.1), n - min (a.1+a.2) (n-b.1), ?_⟩
    omega
  · rintro ⟨x,y,h,k,rfl⟩
    omega

inductive Allocation : List Band → List Nat → Prop
  | nil : Allocation [] []
  | cons {a x xs ys} : inside a x → Allocation xs ys → Allocation (a::xs) (x::ys)

/-- 独立分项的每个容许总数均能反向分解，项数与精度无预设上限。 -/
theorem band_exact (xs : List Band) (n : Nat) :
    inside (totalBand xs) n ↔
    ∃ ys, Allocation xs ys ∧ ys.sum = n := by
  induction xs generalizing n with
  | nil =>
    constructor
    · intro h
      exact ⟨[], .nil, by simpa [inside,totalBand,eq_comm] using h⟩
    · rintro ⟨ys,h,rfl⟩
      cases h
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a xs ih =>
    change inside (combine a (totalBand xs)) n ↔ _
    rw [split_iff]
    constructor
    · rintro ⟨x,y,h,k,rfl⟩
      obtain ⟨ys,g,rfl⟩ := (ih y).mp k
      exact ⟨x::ys,.cons h g,rfl⟩
    · rintro ⟨ys,h,rfl⟩
      cases h with
      | cons hx hy => exact ⟨_,_,hx,(ih _).mpr ⟨_,hy,rfl⟩,rfl⟩

theorem joint_band (xs : List Band) (t : Band) :
    (∃ ys, Allocation xs ys ∧ inside t ys.sum) ↔
    (totalBand xs).1 ≤ t.1+t.2 ∧ t.1 ≤ (totalBand xs).1+(totalBand xs).2 := by
  constructor
  · rintro ⟨ys,h,k⟩
    have g := (band_exact xs _).mpr ⟨ys,h,rfl⟩
    unfold inside at *
    omega
  · intro h
    let n := max (totalBand xs).1 t.1
    have g : inside (totalBand xs) n ∧ inside t n := by unfold n inside; omega
    obtain ⟨ys,p,q⟩ := (band_exact xs n).mp g.1
    exact ⟨ys,p,q.symm ▸ g.2⟩

/-- 六项逐一开关，另加原总数、可加性。撤去一项时该项保持非负。 -/
def ledger (a b c d e f written add : Prop) (t : Nat) :=
  ∃ u v w x y z n : Nat,
    (a → u = LS30.capacity[0]) ∧ (b → v = LS30.capacity[1]) ∧
    (c → w = LS30.capacity[2]) ∧ (d → x = LS30.capacity[3]) ∧
    (e → y = LS30.capacity[4]) ∧ (f → z = LS30.capacity[5]) ∧
    (written → n = NJ42.stated t) ∧ (add → u+v+w+x+y+z = n)

theorem capacity_core (a b c d e f written add : Prop) (t : Nat) :
    ledger a b c d e f written add t ↔
    (a → b → c → d → e → f → written → add → t = 19) := by
  constructor
  · rintro ⟨u,v,w,x,y,z,n,h,i,j,k,l,m,o,p⟩ ha hb hc hd he hf ht hp
    have r := p hp
    rw [h ha,i hb,j hc,k hd,l he,m hf,o ht] at r
    change 22123 = 22104+t at r
    omega
  · intro h
    unfold ledger
    by_cases hw : written
    · by_cases hs : add
      · by_cases ha : a
        · by_cases hb : b
          · by_cases hc : c
            · by_cases hd : d
              · by_cases he : e
                · by_cases hf : f
                  · rw [h ha hb hc hd he hf hw hs]
                    exact ⟨8400,5760,1528,2400,1800,2235,22123,by simp [LS30.capacity,NJ42.stated]⟩
                  · exact ⟨8400,5760,1528,2400,1800,2216+t,22104+t,by simp [hf,LS30.capacity,NJ42.stated]; omega⟩
                · exact ⟨8400,5760,1528,2400,1781+t,2235,22104+t,by simp [he,LS30.capacity,NJ42.stated]; omega⟩
              · exact ⟨8400,5760,1528,2381+t,1800,2235,22104+t,by simp [hd,LS30.capacity,NJ42.stated]; omega⟩
            · exact ⟨8400,5760,1509+t,2400,1800,2235,22104+t,by simp [hc,LS30.capacity,NJ42.stated]; omega⟩
          · exact ⟨8400,5741+t,1528,2400,1800,2235,22104+t,by simp [hb,LS30.capacity,NJ42.stated]; omega⟩
        · exact ⟨8381+t,5760,1528,2400,1800,2235,22104+t,by simp [ha,LS30.capacity,NJ42.stated]; omega⟩
      · exact ⟨8400,5760,1528,2400,1800,2235,22104+t,by simp [hs,LS30.capacity,NJ42.stated]⟩
    · exact ⟨8400,5760,1528,2400,1800,2235,22123,by simp [hw,LS30.capacity]⟩

/-- 按整合向下取整仅为一种观察投影。它能忽略余分，不能反推出精确值。 -/
theorem whole_he :
    LS30.capacity.sum / 24 = NJ42.stated 16 / 24 ∧
    LS30.capacity.sum % 24 = 19 ∧ NJ42.stated 16 % 24 = 16 ∧
    LS30.capacity.sum ≠ NJ42.stated 16 := by decide

/-- 未给误差的约数只保留中心与待定半径。若自由选半径，不能排除任何数。 -/
theorem free_radius (center n : Nat) : ∃ r, X15.within n center r :=
  ⟨center+n,by unfold X15.within; omega⟩

/-- 共享的余分不能拆作独立区间。两边包络有交也不能找到同一读法。 -/
theorem dependent_fraction :
    (∃ n, inside (22119,4) n ∧ inside (22116,4) n) ∧
    (∀ k, (NJ42.capacities k).sum ≠ NJ42.stated k) := by
  refine ⟨⟨22119,by unfold inside; decide⟩,fun k => ?_⟩
  rw [NJ42.capacity_gap]
  omega

/-- 在一段整数日序上，每日严格增加意味着至少增加所隔日数。 -/
theorem rise (f : Nat → Nat) {a b : Nat} (ab : a ≤ b)
    (step : ∀ k, a ≤ k → k < b → f k < f (k+1)) : f a + b ≤ f b + a := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a
            exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have i := ih h (fun k hk u => step k hk (by omega))
      have j := step b h (by omega)
      omega
    · have : a = b+1 := by omega
      subst a
      exact Nat.le_refl _

theorem forced_count (f : Nat → Nat) {a b : Nat} (first : f a = a) (last : f b = b)
    (step : ∀ k, a ≤ k → k < b → f k < f (k+1))
    (d : Nat) (u : a ≤ d) (v : d ≤ b) : f d = d := by
  have lo := rise f u (fun k hk l => step k hk (by omega))
  have hi := rise f v (fun k hk l => step k (by omega) l)
  omega

def lunar (strict : Bool) (f : Nat → Nat) :=
  f 1 = 1 ∧ f 2 = 2 ∧ f 15 = 15 ∧ f 16 = 14 ∧
  ∀ k, 1 ≤ k → k < 15 → if strict then f k < f (k+1) else f k ≤ f (k+1)

def rising (k : Nat) := if k = 16 then 14 else k
def plateau (k : Nat) := if k = 3 then 2 else rising k

theorem lunar_examples : lunar true rising ∧ lunar false rising ∧ lunar false plateau ∧
    rising 3 ≠ plateau 3 := by
  simp [lunar,rising,plateau]
  constructor
  · intros; split <;> split <;> omega
  constructor <;> intros <;> (repeat' split) <;> omega

theorem lunar_strict {f} (h : lunar true f) (d : Nat) (u : 1 ≤ d) (v : d ≤ 15) :
    f d = d := forced_count f h.1 h.2.2.1 h.2.2.2.2 d u v

/-- 经水六条中度数值。留呼给出严格序，与深度无法用一个常比例换算。 -/
theorem foot_order :
    (∀ p ∈ LS11.feet, ∀ q ∈ LS11.feet,
      (p.2.1 < q.2.1 ↔ p.2.2 < q.2.2) ∧ (p.2.2 = q.2.2 → p = q)) ∧
    ¬∃ m n : Nat, 0 < n ∧ ∀ p ∈ LS11.feet, p.2.1 * m = p.2.2 * n := by
  constructor
  · decide
  · rintro ⟨m,n,pos,h⟩
    have a : 1*m = 2*n := h ("足厥陰",1,2) (by decide)
    have b : 2*m = 3*n := h ("足少陰",2,3) (by decide)
    omega

/-- 用部位代替完整记录，会把相同病位的不同补泻与穴位混在一起。 -/
def heartAnswer (drain shu : Bool) :=
  NJCore.applyTable NJ78.meet ["心病",
    (if drain then "泻" else "补") ++ "手心主" ++ (if shu then "俞" else "井")]

theorem heart_cases : heartAnswer true true = ["迎而夺"] ∧
    heartAnswer false false = ["随而济"] ∧ heartAnswer false true = [] ∧
    heartAnswer true false = [] := by decide

theorem need_both :
    (¬∃ f : Bool → List String, ∀ d s, heartAnswer d s = f d) ∧
    (¬∃ f : Bool → List String, ∀ d s, heartAnswer d s = f s) := by
  constructor
  · rintro ⟨f,h⟩
    exact (by decide : heartAnswer true true ≠ heartAnswer true false)
      ((h true true).trans (h true false).symm)
  · rintro ⟨f,h⟩
    exact (by decide : heartAnswer true true ≠ heartAnswer false true)
      ((h true true).trans (h false true).symm)

/-- 痹往来无常处、在分肉间、痛而刺之的局部输入。病已取真，未记取 none。
时间为同一病程中的先后序号，月日另记。复刺是建议，非实施。 -/
structure Visit where
  person : Nat
  course : Nat
  time : Nat
  day : Nat
  leftPain : Bool
  resolved : Option Bool

def compatible (v : Visit) (done : Bool) := v.resolved = none ∨ v.resolved = some done

def repeatPlan (f : Nat → Nat) (v w : Visit) (left : Bool) (count : Nat) :=
  v.person = w.person ∧ v.course = w.course ∧ v.time < w.time ∧
  compatible v false ∧ left = (!w.leftPain) ∧ count = f w.day

theorem repeat_iff {f strict} (h : lunar strict f) (v w : Visit)
    (day : w.day = 15 ∨ w.day = 16) (left : Bool) (count : Nat) :
    repeatPlan f v w left count ↔
    v.person = w.person ∧ v.course = w.course ∧ v.time < w.time ∧
    v.resolved ≠ some true ∧ left ≠ w.leftPain ∧ count + w.day = 30 := by
  have eq : f w.day + w.day = 30 := by
    rcases day with d|d
    · rw [d,h.2.2.1]
    · rw [d,h.2.2.2.1]
  have side : left = (!w.leftPain) ↔ left ≠ w.leftPain := by cases left <;> cases w.leftPain <;> decide
  have result : compatible v false ↔ v.resolved ≠ some true := by
    unfold compatible
    cases v.resolved with
    | none => simp
    | some b => cases b <;> simp
  unfold repeatPlan
  rw [side,result,show count = f w.day ↔ count+w.day = 30 by omega]

theorem repeat_examples (p c t : Nat) :
    let v : Visit := ⟨p,c,t,15,true,some false⟩
    let w : Visit := ⟨p,c,t+1,16,true,none⟩
    repeatPlan rising v w false 14 ∧
    ¬repeatPlan rising v { w with person := p+1 } false 14 ∧
    ¬repeatPlan rising v { w with course := c+1 } false 14 ∧
    ¬repeatPlan rising v v false 15 ∧
    ¬repeatPlan rising { v with resolved := some true } w false 14 ∧
    ¬repeatPlan rising v { w with leftPain := false } false 14 ∧
    ¬repeatPlan rising v w false 15 ∧
    compatible w true ∧ compatible w false := by
  simp [repeatPlan,rising,compatible]


/-- 固定《难经》前段其余五项。试读“强”仅给严格下界。 -/
def withGrain (g : Nat) :=
  LS30.capacity[0] + g + LS30.capacity[2] + LS30.capacity[3] +
    LS30.capacity[4] + LS30.capacity[5]

theorem eight_dou (g : Nat) :
    withGrain g = 876*24+3 ↔ g = 194*24+8 := by
  change 8400+g+1528+2400+1800+2235 = 21027 ↔ g = 4664
  omega

theorem vague_grain :
    190*24 < 194*24+8 ∧ 190*24 < 191*24 ∧
    withGrain (194*24+8) = 876*24+3 ∧ withGrain (191*24) ≠ 876*24+3 := by decide

/-- 《调经论》与《官针》仅在同一人同次所议巨刺上共享方法。
《官针》单取疼痛侧，是否有右脉病只送给《调经论》。 -/
def painGoal (pain pulse bridge : Bool) :=
  let sw := SWCore.run SWMore62.confluenceRules
    ((if pain then [⟨.context,"左痛"⟩] else []) ++
     (if pulse then [⟨.context,"右脉病"⟩] else []))
  let ls := (if pain then ["左"] else []) ++
    (if bridge && sw.contains ⟨.advice,"巨刺"⟩ then ["巨刺"] else [])
  ("所取","右") ∈ LSMore.answers LSMore.bodyOrder ls

set_option maxHeartbeats 1200000 in
theorem pain_route (pain pulse bridge : Bool) :
    painGoal pain pulse bridge ↔ pain = true ∧ pulse = true ∧ bridge = true := by
  unfold painGoal
  cases pain <;> cases pulse <;> cases bridge <;> decide

/-- 缺少手法证据时，同一份左侧资料可扩充为取右、未取右两个判断模型。 -/
theorem side_open :
    ∃ m n, Evidence.Valid (LSMore.bodyOrder.map LSMore.Case.rule) ["左"] m ∧
      Evidence.Valid (LSMore.bodyOrder.map LSMore.Case.rule) ["左"] n ∧
      m ("所取","右") ∧ ¬n ("所取","右") ∧
      ∀ x, x ≠ ("所取","右") → (m x ↔ n x) :=
  Evidence.no_derivation_open (by decide)


theorem nondecreasing {f} (h : lunar false f) {a b : Nat}
    (lo : 1 ≤ a) (ab : a ≤ b) (hi : b ≤ 15) : f a ≤ f b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : a ≤ b
    · have step : f b ≤ f (b+1) := h.2.2.2.2 b (by omega) (by omega)
      exact Nat.le_trans (ih e (by omega)) step
    · rw [show a = b+1 by omega]
      exact Nat.le_refl _

/-- 每一内日的可能值。单个函数同时约束全部日期，不允许逐日任取而破坏顺序。 -/
theorem weak_count (d n : Nat) (lo : 3 ≤ d) (hi : d ≤ 14) :
    (∃ f, lunar false f ∧ f d = n) ↔ 2 ≤ n ∧ n ≤ 15 := by
  constructor
  · rintro ⟨f,h,rfl⟩
    have l := nondecreasing h (a := 2) (b := d) (by decide) (by omega) (by omega)
    have u := nondecreasing h (a := d) (b := 15) (by omega) (by omega) (by decide)
    rw [h.2.1] at l
    rw [h.2.2.1] at u
    exact ⟨l,u⟩
  · intro h
    refine ⟨fun k => if 3 ≤ k ∧ k ≤ 14 then n else rising k, ?_, ?_⟩
    · simp [lunar,rising]
      intros
      repeat' split
      all_goals omega
    · simp [lo,hi]

/-- 同时重现两书的器官小计，不能由小计恢复谷水分量。 -/
def divideGut (grain water : Nat) :=
  [LS30.capacity[0],grain+water,LS30.capacity[3]+LS30.capacity[4],LS30.capacity[5]]

theorem grouped_iff (grain water : Nat) :
    divideGut grain water = NJ42.capacities 16 ↔ grain+water = 7288 := by
  rw [← X15.same_parts.1]
  simp [divideGut, X15.regroup, LS30.capacity]

theorem grouping_loss :
    divideGut 5760 1528 = NJ42.capacities 16 ∧
    divideGut 5759 1529 = NJ42.capacities 16 ∧
    (∀ g, divideGut g 1528 = NJ42.capacities 16 ↔ g = 5760) := by
  simp only [grouped_iff]
  exact ⟨trivial,trivial,fun g => by omega⟩

end MedicalHarness.Unified.Measurement
