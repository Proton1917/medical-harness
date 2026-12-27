import MedicalHarness.Unified.LayerCosts.Cases.BetaValid
import MedicalHarness.Unified.LayerCosts.Cases.LinkBase
import MedicalHarness.Unified.LayerCosts.Cases.MData

namespace MedicalHarness.Unified.LayerCosts.Beta
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {B : Type} {rs : List (Clause Int B)} {r : Clause Int B} {hidden : Val B → Prop}

theorem Paid.global_on (p : Paid rs r) : contains (ext rs (val Link.top)) r.needs :=
  fun z h => ext_mono rs (covered.mp (by decide +kernel : subset betaTop Link.top)) _ (p.on z h)

def observations : Terms := [6434,-2971,6917,36489,-24082]
def rest (i : Int) : Terms :=
  [i,36475,36476] ++ (if i = -2971 then [36488] else if i = -24082 then [36062] else [])
def before (i : Int) : Terms := 36486 :: rest i

private theorem insert_eq (w : Terms) (x : Int) : val (x :: w) = put (val w) x := by
  funext z
  simp [val,put,or_comm]

/-- 各行另取原律的前件，撤条件和补目标分别恢复原表。 -/
theorem read (e : Exact rs source Replay.consistent hidden) (i : Int) (hi : i ∈ observations) :
    ∃ r ∈ rs, Direct rs r ∧ (data false).start rs r i := by
  have chk : ∀ j ∈ observations, bad (before j) 35745 ∧ (35745 : Int) ∉ before j ∧
      model laws (35745 :: before j) ∧ model laws (rest j) ∧ subset (before j) (row false j) :=
    by decide +kernel
  obtain ⟨missed,lost,fix,good,le⟩ := chk i hi
  have add : source (put (val (before i)) 35745) := by rw [← insert_eq]; exact model_ok fix
  have small : sub (val (before i)) (put (val (before i)) 35745) := fun _ h => .inl h
  have incl : sub (erase (val (before i)) 36486) (val (rest i)) :=
    fun _ h => (List.mem_cons.mp h.1).resolve_left h.2
  obtain ⟨r,mem,visible,hid,uses,gives⟩ := Strong.reader_gap e (bad_sound missed lost)
    (fun x h m => add.1 x (small x h) (small _ m)) add (model_ok good)
    (fun h => lost (List.mem_cons_of_mem _ h)) incl
  have act : (data false).start rs r i :=
    fun z hz => ext_mono rs (covered.mp le) _ (body.mpr ⟨visible,hid⟩ z hz)
  exact ⟨r,mem,⟨uses,⟨i,act⟩,gives.imp_right fun ⟨b,g,_⟩ => ⟨b,g⟩⟩,act⟩

private theorem select {R : Type} (xs : List R) (p : R → Prop) :
    ∃ l : List R, l.Nodup ∧ ∀ r, r ∈ l ↔ r ∈ xs ∧ p r := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨l,nd,mem⟩ := ih
    by_cases yes : p a ∧ a ∉ l
    · refine ⟨a::l,List.nodup_cons.mpr ⟨yes.2,nd⟩,?_⟩
      intro r
      rw [List.mem_cons,List.mem_cons,mem]
      exact ⟨fun h => h.elim (by rintro rfl; exact ⟨.inl rfl,yes.1⟩)
        (fun k => ⟨.inr k.1,k.2⟩),fun h => h.1.imp_right (fun k => ⟨k,h.2⟩)⟩
    refine ⟨l,nd,?_⟩
    intro r
    rw [List.mem_cons]
    constructor
    · exact fun h => ⟨.inr ((mem r).mp h).1,((mem r).mp h).2⟩
    rintro ⟨rfl|m,hr⟩
    · exact Classical.byContradiction (fun n => yes ⟨hr,n⟩)
    exact (mem r).mpr ⟨m,hr⟩

def shared : List Nat := [25598,25600,25605,25611,25637,25638,25643,25645,25647,27724,
  27725,27726,41020,41021,41022,41026,41027,42120,42123,42124]

def unique (b : Bool) : Nat := if b then 25604 else 25603

def offer (b : Bool) (p : M409.Point) : Bool :=
  if p.key = 0 then cols.contains p.head else (top b).contains p.key

theorem menu : ∀ b : Bool, ∀ i ∈ M409.ids, offer b (M409.row i) →
    i ∈ unique b :: shared ∨ i = 27514 ∨ i = 25404 ∨ i = 27040 := by decide +kernel

variable {b : Bool} {p : M409.Point} {a : Edge Int Int}

private theorem usable (m : p.Paid rs r)
    (active : ∃ i, (data b).start rs r i)
    (shape : (∃ x ∈ cols, r.gives = some (.inl x)) ∨ ∃ z, r.gives = some (.inr z)) :
    offer b p := by
  obtain ⟨i,on⟩ := active
  have paid := m.pays.1.2
  unfold offer
  split
  · rename_i zero
    have no : ∀ x, ¬p.probe.remove x := fun _ h => h.1 zero
    obtain ⟨_,⟨x,eq,_⟩|⟨x,h,_⟩⟩ := m.good.2.2.1
    · have add : p.head = x := by
        simpa [M409.Point.probe, show p.head ≠ 0 by
          intro he; simp [M409.Point.probe,he] at eq] using eq
      rcases shape with ⟨z,hz,g⟩|⟨z,g⟩
      · rw [g] at paid
        rw [add,paid.2.1 x eq]
        exact List.contains_iff_mem.mpr hz
      rw [g] at paid
      obtain ⟨y,rem,_⟩ := paid
      exact (no y rem).elim
    exact (no x h).elim
  · rename_i nz
    have read : Sum.inl p.key ∈ r.needs := by
      rcases shape with ⟨z,_,g⟩|⟨z,g⟩
      · rw [g] at paid
        exact paid.2.2 p.key ⟨nz,rfl⟩
      rw [g] at paid
      obtain ⟨x,h,k⟩ := paid
      exact h.2 ▸ k
    exact List.contains_iff_mem.mpr (row_top b i p.key (on _ read))

private theorem can_offer (m : p.Paid rs r)
    (h : TwoContexts.Price (data b) rs r ∨ (b = false ∧ Direct rs r)) : offer b p := by
  rcases h with ⟨_,_,i,y,z,col,_,on,out,_,_,kind⟩ | ⟨rfl,_,active,shape⟩
  · apply usable m ⟨i,fun x hx => ext_mono rs (fun _ hz => hz.1) x (on x hx)⟩
    cases z with
    | inl x =>
      change x = y at kind
      exact .inl ⟨x,kind.symm ▸ col,out⟩
    | inr z => exact .inr ⟨z,out⟩
  · exact usable m active (shape.imp_left fun h => ⟨35745,by decide,h⟩)

private theorem two_outside (m : p.Paid rs r) (u : (data b).Uses rs r a)
    (fix : p.head ≠ 0) (notcol : p.head ∉ cols)
    (index : p.key = 721 ∨ p.key = 35505)
    (le : subset (row b 39200) p.off) : False := by
  have one : ∀ k : Bool, ∀ i ∈ keys, (721 : Int) ∈ row k i ∨ (35505 : Int) ∈ row k i →
      i = 35505 := by decide +kernel
  have sole : ∀ x, p.probe.remove x → ∀ i, (data b).row i x → i = 35505 := by
    intro x hx i hi
    apply one b i (key hi)
    rw [hx.2] at hi
    change p.key ∈ row b i at hi
    rcases index with h|h
    · exact .inl (h ▸ hi)
    exact .inr (h ▸ hi)
  have two : ∀ k : Bool, ∀ y ∈ cols, y ∈ row k 35505 →
      ∀ i ∈ keys, y ∈ row k i → i = 35505 ∨ i = 39200 := by decide +kernel
  have add : p.probe.insert = some p.head := by simp [M409.Point.probe,fix]
  have eq := u.one_rise (valid b) m.mem m.pays add notcol sole
    (k := 39200) (fun y hy here i hi => two b y hy here i (key hi) hi)
  obtain ⟨_,_,z,_,_,_,out,_,edge,_⟩ := u
  rw [← edge] at eq
  cases z with
  | inl z => contradiction
  | inr z =>
    have nz : p.key ≠ 0 := index.elim (by intro h; rw [h]; decide) (by intro h; rw [h]; decide)
    have both := (Edge.rise.inj eq).2
    have atG : (data b).support rs (.inr z) 39200 := by rw [both]; exact .inr rfl
    exact m.absent nz z out (h_mono rs (covered.mp le) z atG)

/-- 27514 的补回赋值落在各列反模型中。另两项迫使唯一可能的隐升弧
    从 H 到 GH，和第七行已包含于删项赋值相冲突。 -/
theorem credit (e : Exact rs source Replay.consistent hidden) {i : Nat} (hi : i ∈ M409.ids)
    (m : (M409.row i).Paid rs r)
    (h : TwoContexts.Price (data b) rs r ∨ (b = false ∧ Direct rs r)) :
    i ∈ unique b :: shared := by
  rcases menu b i hi (can_offer m h) with yes | eq | outside
  · exact yes
  · subst i
    have p : Paid rs r := h.elim (fun k => .inl ⟨b,k⟩) (fun k => .inr k.2)
    have add : (M409.row 27514).probe.insert = some 38970 := by decide +kernel
    have le : sub (put (M409.row 27514).probe.point 38970) (val alphaTop) := by
      have inc := covered.mp (by decide +kernel : subset (M409.row 27514).w alphaTop)
      rintro x (mem|rfl)
      · exact inc x mem
      exact (by decide : (38970:Int) ∈ alphaTop)
    apply False.elim (p.no_alpha e m.mem ?_)
    exact fun z hz => ext_mono rs le _ (body.mpr
      ⟨fun _ k => .inl (m.pays.1.1 _ k),m.pays.2 38970 add⟩ z hz)
  · have test : ∀ k ∈ [25404,27040], (M409.row k).head ≠ 0 ∧ (M409.row k).head ∉ cols ∧
        ((M409.row k).key = 721 ∨ (M409.row k).key = 35505) ∧
        (∀ s : Bool, subset (row s 39200) (M409.row k).off) ∧ (36486 : Int) ∉ (M409.row k).w :=
      by decide +kernel
    obtain ⟨fix,notcol,index,both,off⟩ := test i (by simpa using outside)
    rcases h with ⟨_,_,u⟩ | ⟨_,read,_⟩
    · exact (two_outside m u fix notcol index (both b)).elim
    exact (off (m.pays.1.1 _ read)).elim

/-- 在任意精确实现中选取与 409 个已用位置都不同的实际律。 -/
theorem six (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs) :
    ∃ extra : List (Clause Int B), extra.Nodup ∧ extra ⊆ rs ∧ (∀ r ∈ extra, r ∉ m.list) ∧
      6 ≤ extra.length ∧ ∀ r ∈ extra, Paid rs r := by
  obtain ⟨extra,nd,mem⟩ := select rs (fun r => r ∉ m.list ∧ Paid rs r)
  refine ⟨extra,nd,fun {r} h => ((mem r).mp h).1,fun r h => ((mem r).mp h).2.1,
    ?_,fun r h => ((mem r).mp h).2.2⟩
  have pool (b : Bool) (r : Clause Int B) (inRs : r ∈ rs)
      (h : TwoContexts.Price (data b) rs r ∨ (b = false ∧ Direct rs r)) :
      r ∈ m.pick (unique b) :: (shared.map m.pick ++ extra) := by
    by_cases old : r ∈ m.list
    · obtain ⟨i,hi,eq⟩ := List.mem_map.mp old
      subst r
      have usable := credit e hi (m.paid i hi) h
      rw [List.mem_cons,List.mem_append]
      exact (List.mem_cons.mp usable).elim
        (fun id => .inl (congrArg m.pick id))
        (fun id => .inr (.inl (List.mem_map.mpr ⟨i,id,rfl⟩)))
    exact List.mem_cons_of_mem _ (List.mem_append_right _ ((mem r).mpr
      ⟨inRs,old,h.elim (fun k => .inl ⟨b,k⟩) (fun k => .inr k.2)⟩))
  obtain ⟨_,left,_⟩ := network e (valid false)
  obtain ⟨_,right,_⟩ := network e (valid true)
  refine TwoContexts.six_new (matches_data false) (matches_data true) left right
    (shared.map m.pick) extra (m.pick (unique false)) (m.pick (unique true))
    (by rw [List.length_map]; rfl) (fun r hr ok => pool false r hr (.inl ok))
    (fun r hr ok => pool true r hr (.inl ok)) 36486 ?_ observations (by decide) (by decide) ?_
  · exact fun i h => (by decide : (36486:Int) ∉ top true) (row_top true i _ h)
  · intro i hi
    obtain ⟨r,hr,pr,act⟩ := read e i hi
    exact ⟨r,pool false r hr (.inr ⟨rfl,pr⟩),act,pr.1⟩

end MedicalHarness.Unified.LayerCosts.Beta
