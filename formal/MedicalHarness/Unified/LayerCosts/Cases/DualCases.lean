import MedicalHarness.Unified.LayerCosts.Shared
import MedicalHarness.Unified.LayerCosts.ScopeCases
import MedicalHarness.Unified.LayerCosts.Cases.LinkBase

/-! 在同一张余表上核实两对共同出口和另一处可补点。 -/
namespace MedicalHarness.Unified.LayerCosts.Link.Dual
open Global Global.Joint Irredundance Irredundance.Factor
open Scope.Finite DualRoutes

def menu : List (List Nat) :=
  [[27228],[27228],[27229],[27229],[],[39796],[39796],[28608],[28608],[28608]]

def leftPair : Pair Int :=
  ⟨val [38162,38626,38633], val [2503,5533,35651,38162,40696], [38162], 37037⟩

def rightPair : Pair Int := ⟨val [1469,55110], val [39727,55110], [55110], 55126⟩

def lastPoint : Trial Int :=
  ⟨val [1469,2503,24128,33715,38162], 37037,
    val [2503,24128,33715,38162,39727,55110,55126]⟩

private def gaps (xs : Terms) (y : Int) : Bool :=
  model laws (y::xs) && !(xs.contains y) &&
    laws.any (fun r => subset r.needs xs && r.gives == some y)

/-- 每份缺项点都有实际触发的余表律，补回该后件须同时符合整张余表。 -/
private theorem hole {xs : Terms} {y : Int} (ok : gaps xs y) :
    Section.Hole source Replay.consistent (val xs) y := by
  obtain ⟨h,trigger⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨cap,miss⟩ := Bool.and_eq_true_iff.mp h
  have valid := model_ok cap
  have eq : put (val xs) y = val (y::xs) := by
    funext a
    simp [put,val,or_comm]
  have clean : Replay.consistent (val xs) :=
    fun x hx nx => valid.1 x (.tail _ hx) (.tail _ nx)
  have off : ¬val xs y := by simpa [val] using miss
  refine ⟨?_,clean,eq.symm ▸ (show source (val (y::xs)) from valid),off⟩
  intro good
  obtain ⟨r,hr,on⟩ := List.any_eq_true.mp trigger
  obtain ⟨bodyOk,out⟩ := Bool.and_eq_true_iff.mp on
  have ready : contains (val xs) r.needs := by
    simpa only [subset,List.all_eq_true,List.contains_iff_mem] using bodyOk
  obtain ⟨z,hz,here⟩ := good.2 r hr ready
  obtain rfl := Option.some.inj (hz.symm.trans (eq_of_beq out))
  exact off here

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem left_valid : Valid source Replay.consistent leftPair := by
  refine ⟨hole (xs := [38162,38626,38633]) (y := 37037) (by decide +kernel),
    hole (xs := [2503,5533,35651,38162,40696]) (y := 37037) (by decide +kernel),
    ?_,model_ok (t := laws) (v := [38162]) (by decide +kernel),by simp [Pair.bg,leftPair]⟩
  intro i hi
  simp [meet,leftPair,Pair.bg,val] at hi ⊢
  omega

theorem right_valid : Valid source Replay.consistent rightPair := by
  refine ⟨hole (xs := [1469,55110]) (y := 55126) (by decide +kernel),
    hole (xs := [39727,55110]) (y := 55126) (by decide +kernel),
    ?_,model_ok (t := laws) (v := [55110]) (by decide +kernel),by simp [Pair.bg,rightPair]⟩
  intro i hi
  simp [meet,rightPair,Pair.bg,val] at hi ⊢
  omega

theorem point_valid : lastPoint.Valid source Replay.consistent rightPair := by
  refine ⟨hole (xs := [1469,2503,24128,33715,38162]) (y := 37037) (by decide +kernel),
    model_ok (t := laws) (v := [2503,24128,33715,38162,39727,55110,55126]) (by decide +kernel),
    ?_,by simp [lastPoint,val]⟩
  intro i hi
  simp [lastPoint,rightPair,val] at hi ⊢
  omega

/-- 分开两处费用的证据只给可见模型，不要求猜测任何候选的隐项。 -/
theorem separated : DualRoutes.Apart source leftPair rightPair lastPoint := by
  refine ⟨by decide,?_,?_,?_⟩
  · rintro _ (rfl|rfl) i hi <;> simp [leftPair,rightPair,Pair.bg,meet,val] at hi ⊢ <;> omega
  · rintro _ (rfl|rfl) i hi <;> simp [leftPair,lastPoint,meet,val] at hi ⊢ <;> omega
  · rintro _ (rfl|rfl)
    · refine ⟨val [37037,38162,38626,38633,55110],model_ok (by decide +kernel),?_,?_,by simp [rightPair,val]⟩
      · intro i hi
        simp [leftPair,val] at hi ⊢
        omega
      · simp [contains,rightPair,val]
    · refine ⟨val [2503,5533,35651,37037,38162,40696,55110],model_ok (by decide +kernel),
        ?_,?_,by simp [rightPair,val]⟩
      · intro i hi
        simp [leftPair,val] at hi ⊢
        omega
      · simp [contains,rightPair,val]

/-- 逐项核对触发模型、显前件上界、后件种类、必读项和可转用的后果。 -/
theorem shape : firstRanges leftPair ++ secondRanges rightPair lastPoint =
    (areas[3]?.getD []).map Arm.range := by
  let t : Terms := [37037,38162,38626,38633]
  let r : Terms := [2503,5533,35651,37037,38162,40696]
  let q : Terms := [1469,55110,55126]
  let s : Terms := [39727,55110,55126]
  let x : Terms := [1469,2503,24128,33715,37037,38162]
  change _ = ([
    ⟨t,t.erase 37037,[some 37037],[],[],[]⟩,
    ⟨r,r.erase 37037,[some 37037],[],[],[]⟩,
    ⟨t,t.erase 37037,[none],[[38626,38633]],[],[]⟩,
    ⟨t,t.erase 37037,[none],[],[],[([38162],[37037])]⟩,
    ⟨r,r.erase 37037,[none],[],[],[([38162],[37037])]⟩,
    ⟨q,q.erase 55126,[some 55126],[],[],[]⟩,
    ⟨s,s.erase 55126,[some 55126],[],[],[]⟩,
    ⟨q,q.erase 55126,[none],[[1469]],[],[]⟩,
    ⟨q,q.erase 55126,[none],[],[],[([55110],[55126])]⟩,
    ⟨x,x.erase 37037,[none,some 37037],[[1469]],[],[]⟩] : List Arm).map Arm.range
  simp [firstRanges,secondRanges,commonRanges,exitAt,readsAt,signalAt,
    Arm.range,leftPair,rightPair,lastPoint,Pair.bg,t,r,q,s,x,val,put,
    funext_iff,or_comm,or_left_comm,or_assoc]
  grind

open Section.Outputs SupportPath
variable {B : Type} {rs kept : List (Rule B)} {hidden : Val B → Prop}
  {r : Rule B} {p : Pair Int} {w d : Val Int} {y : Int}

/-- 只取缺项点相应的那一个范围，区别共用出口、读显项和传递强项。 -/
private theorem ready (on : On rs w r) :
    contains (ext rs (put w y)) r.needs :=
  fun x hx => ext_mono rs (fun _ h => .inl h) x (body.mpr on x hx)

private theorem byExit (ok : source (put w y)) (mem : r ∈ rs)
    (on : On rs w r) (out : r.gives = some (.inl y)) :
    Scope.Pays source rs (exitAt w y) r :=
  ⟨mem,ok,ready on,on.1,⟨_,out,rfl,by simp [exitAt]⟩,by simp [exitAt],by simp [exitAt]⟩

private theorem byInput {allow : Bool} (ok : source (put w y)) (mem : r ∈ rs)
    (on : On rs w r) (off : ¬vis r d)
    (kind : Hidden r ∨ (allow = true ∧ r.gives = some (.inl y))) :
    Scope.Pays source rs (readsAt w y d allow) r := by
  refine ⟨mem,ok,ready on,on.1,?_,?_,by simp [readsAt]⟩
  · rcases kind with ⟨_,g⟩|⟨yes,g⟩
    · exact ⟨_,g,.inl rfl,by simp [readsAt]⟩
    · exact ⟨_,g,.inr ⟨yes,rfl⟩,by simp [readsAt]⟩
  · intro f hf
    obtain rfl := List.mem_singleton.mp hf
    apply Classical.byContradiction
    exact fun no => off fun a ha => Classical.byContradiction fun n => no ⟨a,⟨on.1 a ha,n⟩,ha⟩

private theorem bySignal (e : Exact rs source Replay.consistent hidden)
    (ok : source (put w p.goal)) (mem : r ∈ rs) (on : On rs w r)
    (kind : Hidden r) (signal : Signal rs source hidden p r) :
    Scope.Pays source rs (signalAt w p) r := by
  obtain ⟨b,g⟩ := kind
  refine ⟨mem,ok,ready on,on.1,⟨_,g,rfl,by simp [signalAt]⟩,by simp [signalAt],?_⟩
  intro a ha u valid base hit
  obtain rfl := List.mem_singleton.mp ha
  obtain ⟨z,strong,use⟩ := signal
  rintro x rfl
  exact (Scope.force_step e mem strong use valid base hit).1

private abbrev allRanges := firstRanges leftPair ++ secondRanges rightPair lastPoint

private theorem assigned {pick : Nat → Rule B} (limit : Limited rs kept pick allRanges menu)
    {a : Scope.Range Int} {n : Nat} (i : Nat)
    (index : allRanges[i]? = some a) (slot : menu[i]? = some [n])
    (orig : r ∈ kept) (charge : Scope.Pays source rs a r) : pick n = r := by
  obtain ⟨j,hj,found⟩ := limit i r orig a index charge
  rw [slot] at hj
  obtain rfl := List.mem_singleton.mp hj
  exact found

/-- 旧池上两路的出口和入口各至多占一个位置，第一对右点的强项另计。 -/
theorem slots (e : Exact rs source Replay.consistent hidden) (pick : Nat → Rule B)
    (only : Only rs kept pick 3 menu) :
    Slots rs source hidden leftPair rightPair lastPoint kept := by
  have limit : Limited rs kept pick allRanges menu := by
    unfold allRanges
    rw [shape]
    exact only
  have outP (r : Rule B) (m : r ∈ kept) (h : Exit rs leftPair r) : pick 27228 = r := by
    rcases h with ⟨mem,g,on|on⟩
    · exact assigned limit 0 rfl rfl m (byExit left_valid.left.2.2.1 mem on g)
    · exact assigned limit 1 rfl rfl m (byExit left_valid.right.2.2.1 mem on g)
  have gateP (r : Rule B) (m : r ∈ kept) (h : Gate rs source hidden leftPair r) :
      pick 27229 = r := by
    rcases h with ⟨mem,on,kind,off|strong⟩
    · exact assigned limit 2 rfl rfl m (byInput left_valid.left.2.2.1 mem on off (.inl kind))
    · exact assigned limit 3 rfl rfl m (bySignal e left_valid.left.2.2.1 mem on kind strong)
  have outQ (r : Rule B) (m : r ∈ kept) (h : Exit rs rightPair r) : pick 39796 = r := by
    rcases h with ⟨mem,g,on|on⟩
    · exact assigned limit 5 rfl rfl m (byExit right_valid.left.2.2.1 mem on g)
    · exact assigned limit 6 rfl rfl m (byExit right_valid.right.2.2.1 mem on g)
  have gateQ (r : Rule B) (m : r ∈ kept)
      (h : Gate rs source hidden rightPair r ∨ lastPoint.read rs r) : pick 28608 = r := by
    rcases h with ⟨mem,on,kind,off|strong⟩|⟨mem,on,off,kind⟩
    · exact assigned limit 7 rfl rfl m (byInput right_valid.left.2.2.1 mem on off (.inl kind))
    · exact assigned limit 8 rfl rfl m (bySignal e right_valid.left.2.2.1 mem on kind strong)
    · exact assigned limit 9 rfl rfl m (byInput point_valid.issue.2.2.1 mem on off
        (kind.elim (fun g => .inr ⟨rfl,g⟩) Or.inl))
  refine ⟨fun r s a b x y => (outP r x a).symm.trans (outP s y b),
    fun r s a b x y => (gateP r x a).symm.trans (gateP s y b), ?_,
    fun r s a b x y => (outQ r x a).symm.trans (outQ s y b),
    fun r s a b x y => (gateQ r x a).symm.trans (gateQ s y b)⟩
  rintro t ⟨mem,on,kind,signal⟩ orig
  obtain ⟨j,hj,_⟩ := limit 4 t orig _ rfl (bySignal e left_valid.right.2.2.1 mem on kind signal)
  exact List.not_mem_nil hj

/-- 具体 551 律表上的第四组。两条所取的律彼此不同，也不在保留名单中。 -/
theorem entry (e : Exact rs source Replay.consistent hidden) (pick : Nat → Rule B)
    (only : Only rs kept pick 3 menu) : Entry rs kept 3 2 := by
  obtain ⟨r,s,h⟩ := DualRoutes.certified e left_valid right_valid point_valid separated
    (slots e pick only)
  exact ⟨group leftPair rightPair lastPoint r s,h,shape,rfl⟩

end MedicalHarness.Unified.LayerCosts.Link.Dual
