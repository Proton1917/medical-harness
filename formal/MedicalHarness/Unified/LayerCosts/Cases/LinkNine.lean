import MedicalHarness.Unified.LayerCosts.Cases.LinkRows

namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite Eleven

variable {B : Type} {rs kept xs : List (Rule B)} {hidden : Val B → Prop}
    {r gate peer : Rule B} {m : M409.Assignment rs} {take : List Arm → Rule B}

def lastGate : List Arm := (Seven.entries[6]'(by decide)).arms

private theorem last_unique {u : Seven.Record} (hu : u ∈ Seven.entries) (h : u.id = 31405) :
    u.arms = lastGate := by
  simp only [Seven.entries,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction

theorem limit_rows (e : Exact rs source Replay.consistent hidden)
    (pair : Selects rs m take) (all : ∀ r ∈ kept, Existing rs m take r) :
    Eleven.Limited m (take lastGate) kept := by
  intro i t hr charge
  obtain ⟨far,off,cut,_⟩ := row_side i
  have miss (on : contains (ext rs (val top)) t.needs) : False :=
    Scope.separate e off charge.1 (plate_paid e charge.1.mem on) rfl
  rcases all t hr with h|h|h|h|h
  · exact old_rows e m _ i t h charge
  · exact (miss h.on).elim
  · exact (miss h.global_on).elim
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,ha,pay⟩ := (pair.2 x hx).2
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    rcases cut u hu with ⟨same,allowed⟩|no
    · exact ⟨31405,allowed,by rw [last_unique hu same]; rfl⟩
    exact (Scope.separate e (no a ha) charge.1 pay rfl).elim
  exact (h.exclude_range charge.1 far).elim

private theorem full {gs : List (Group Int B)} (ok : ∀ g ∈ gs, Certified source rs kept g) :
    (gs.map Group.price).sum ≤ (gs.flatMap Group.actual).length ∧
    ((gs.map Group.price).sum = (gs.flatMap Group.actual).length →
      ∀ g ∈ gs, g.credit = [] ∧ g.actual.length = g.price) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨n,eq⟩ := ih (fun z hz => ok z (.tail _ hz))
    have size := (ok g (.head _)).enough
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    refine ⟨by omega,?_⟩
    intro total t m
    rcases List.mem_cons.mp m with rfl|rest
    · exact ⟨List.length_eq_zero_iff.mp (by omega),by omega⟩
    exact eq (by omega) t rest

def Added (rs : List (Rule B)) (peer r : Rule B) :=
  ∃ i : Fin 10, Pays source rs (row i).arm.range r ∧ (i=2 → peer=r)

private theorem decode {gs : List (Group Int B)}
    (shape : gs.map Group.ranges = lineGroups.map (List.map Arm.range))
    (fees : gs.map Group.price = [2,1,1,1,1,1,1,1])
    (cert : ∀ g ∈ gs, Certified source rs kept g)
    (len : (gs.flatMap Group.actual).length=9) :
    ∃ peer, Pays source rs (row 2).arm.range peer ∧
      ∀ r ∈ gs.flatMap Group.actual, Added rs peer r ∧ r ∉ kept := by
  have exactSize := (full cert).2 (by rw [fees,len]; rfl)
  cases gs with
  | nil => contradiction
  | cons x tail =>
    cases tail with
    | nil => simp at fees
    | cons y rest =>
      simp only [lineGroups,List.map_cons,List.cons.injEq] at shape fees
      have hy : y ∈ x::y::rest := .tail _ (.head _)
      obtain ⟨peer,one⟩ := List.length_eq_one_iff.mp ((exactSize y hy).2.trans fees.2.1)
      obtain ⟨s,hs,used⟩ := (cert y hy).covered peer (by simp [one])
      rw [shape.2.1] at hs
      have h : s = (row 2).arm.range := List.mem_singleton.mp hs
      refine ⟨peer,h ▸ used,?_⟩
      intro r hr
      obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp hr
      have no : r ∉ kept := by
        intro old
        have bad := (cert g hg).overlap r mem old
        rw [(exactSize g hg).1] at bad
        contradiction
      refine ⟨?_,no⟩
      obtain ⟨scope,allowed,paid⟩ := (cert g hg).covered r mem
      rcases List.mem_cons.mp hg with rfl|hg
      · rw [shape.1] at allowed
        simp only [pairArms,List.map_cons,List.map_nil,List.mem_cons,
          List.not_mem_nil,or_false] at allowed
        rcases allowed with rfl|rfl
        · exact ⟨0,paid,by intro z; contradiction⟩
        · exact ⟨1,paid,by intro z; contradiction⟩
      rcases List.mem_cons.mp hg with rfl|tail
      · rw [one,List.mem_singleton] at mem
        exact ⟨2,mem.symm ▸ (show Pays source rs (row 2).arm.range peer from h ▸ used),fun _ => mem.symm⟩
      have inside : scope ∈ (rest.map Group.ranges).flatten :=
        List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨g,tail,rfl⟩,allowed⟩
      rw [shape.2.2] at inside
      simp only [pairArms,oneArm,List.map_cons,List.map_nil,List.flatten_cons,
        List.flatten_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl|rfl|rfl|(rfl|rfl)|rfl|rfl
      · exact ⟨3,paid,by intro z; contradiction⟩
      · exact ⟨4,paid,by intro z; contradiction⟩
      · exact ⟨5,paid,by intro z; contradiction⟩
      · exact ⟨6,paid,by intro z; contradiction⟩
      · exact ⟨7,paid,by intro z; contradiction⟩
      · exact ⟨8,paid,by intro z; contradiction⟩
      · exact ⟨9,paid,by intro z; contradiction⟩

theorem row_tracks (e : Exact rs source Replay.consistent hidden)
    (m : M409.Assignment rs) (gate : Rule B) (chosen : ∀ r ∈ xs, Added rs peer r) :
    Tracks rs xs (label m gate peer) := by
  intro cfg hc j r hr s hs pay
  obtain ⟨i,p,own⟩ := chosen r hr
  obtain ⟨a,h,rfl⟩ := by_index hs
  rcases (row_side i).2.2.2 cfg hc a j h with ⟨two,allow⟩|miss
  · exact ⟨27331,allow,own two⟩
  · exact (Scope.separate e miss p pay rfl).elim

def Cross (rs : List (Rule B)) (r : Rule B) :=
  ∃ a ∈ crossArms, Pays source rs a.range r

/-- 若右对照点另用一个显出口，五组都不可能把它选作自己的律。 -/
theorem cross_out (head : r.gives = some (.inl 54772)) (m : M409.Assignment rs)
    (gate peer : Rule B) : Tracks rs [r] (label m gate peer) := by
  have all : configs.all (fun q => q.1.all fun a => !a.gives.contains (some 54772)) = true :=
    by decide +kernel
  intro q hq j s mem u atJ charge
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? atJ)
  obtain ⟨z,eq,allowed,_⟩ := charge.output
  obtain rfl := Option.some.inj (eq.symm.trans head)
  have off := List.all_eq_true.mp (List.all_eq_true.mp all q hq) a ha
  have given : some (54772:Int) ∈ a.gives := allowed
  simp [given] at off

/-- 组证书附带的实际律和范围，足够在后面的分配中逐条复用。 -/
theorem nine_positions (e : Exact rs source Replay.consistent hidden)
    (pair : Selects rs m take) (all : ∀ t ∈ kept, Existing rs m take t) :
    ∃ (peer : Rule B) (extra : List (Rule B)),
      Taken rs extra 9 ∧ Separate kept extra ∧
      Sum.inl 35508 ∉ peer.needs ∧
      (∀ r ∈ extra, Added rs peer r) ∧
      (∀ r ∈ extra, ¬Cross rs r) := by
  have room := room_of_limited m _ (limit_rows e pair all)
  obtain ⟨gs,shape,fees,cert,len⟩ := Eleven.nine e room
  have dis : gs.Pairwise (Scope.Apart source) := by
    change gs.Pairwise (fun g h => ApartLists source g.ranges h.ranges)
    rw [←List.pairwise_map,shape]
    exact (List.pairwise_cons.mp Eleven.apart).2
  obtain ⟨peer,fit,used⟩ := decode shape fees cert len
  have taken : Taken rs (gs.flatMap Group.actual) 9 := by
    refine ⟨Scope.independent e cert dis,?_,by omega⟩
    intro t ht
    obtain ⟨g,hg,paid⟩ := List.mem_flatMap.mp ht
    obtain ⟨_,_,p⟩ := (cert g hg).covered t paid
    exact p.mem
  have apartCross : ∀ r ∈ gs.flatMap Group.actual, ¬Cross rs r := by
    rintro r hr ⟨a,ha,q⟩
    obtain ⟨g,hg,on⟩ := List.mem_flatMap.mp hr
    obtain ⟨s,hs,p⟩ := (cert g hg).covered r on
    have inside : g.ranges ∈ lineGroups.map (List.map Arm.range) :=
      shape ▸ List.mem_map.mpr ⟨g,hg,rfl⟩
    have cut := (List.pairwise_cons.mp Eleven.apart).1 _ inside _
      (List.mem_map.mpr ⟨a,ha,rfl⟩) s hs
    exact Scope.separate e cut q p rfl
  exact ⟨peer,_,taken,fun r hr h => (used r h).2 hr,
    fun read => (by decide +kernel : (35508:Int) ∉ (row 2).m) (fit.inputs _ read),
    fun r h => (used r h).1,apartCross⟩

theorem rows_gain (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (base : Taken rs kept n) (pair : Selects rs m take)
    (all : ∀ t ∈ kept, Existing rs m take t)
    (track : ∀ peer, Tracks rs kept (label m (take pairGate) peer)) :
    n + 9 + 8 ≤ rs.length := by
  obtain ⟨peer,l,valid,sep,no,added,_⟩ := nine_positions e pair all
  have comb := base.append valid sep
  have tr := (track peer).add (row_tracks e m _ added)
  have bound := phases e m _ peer no tr comb.unique comb.member
  exact Nat.le_trans (Nat.add_le_add_right comb.size _) bound

theorem lower_rows (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (ac : Taken rs xs n) (outside : ∀ t ∈ xs, t ∉ m.list)
    (alpha : ∀ t ∈ xs, Alpha.Paid rs t) : 459 + n ≤ rs.length := by
  obtain ⟨_,take,base,pair,all,track⟩ := assemble e m ac outside alpha
  have bound := rows_gain e m base pair all track
  omega

theorem lower459 (e : Exact rs source Replay.consistent hidden) : 459 ≤ rs.length := by
  obtain ⟨m⟩ := M409.build e
  exact lower_rows (n:=0) (xs:=[]) e m ⟨by simp,by simp,by simp⟩ (by simp) (by simp)

/-- 追加一条尚未选取的实际律。 -/
theorem Taken.more (k : Taken rs kept n) (mem : r ∈ rs) (new : r ∉ kept) :
    Taken rs (kept ++ [r]) (n+1) := by
  refine k.append ⟨by simp,?_,by simp⟩ ?_
  · intro t ht
    exact (List.mem_singleton.mp ht).symm ▸ mem
  · intro t ht eq
    exact new (List.mem_singleton.mp eq ▸ ht)

/-- 共同入口由单独的分离见证选出。九个双结论位置不可能与它重合。
    一并保留两组的触发信息，供三路比较及最后五组使用。 -/
theorem add_ten (e : Exact rs source Replay.consistent hidden)
    (base : Taken rs kept n) (pair : Selects rs m take)
    (all : ∀ t ∈ kept, Existing rs m take t)
    (tracks : ∀ peer, Tracks rs kept (label m (take pairGate) peer))
    (fresh : r ∉ kept) (paid : Cross rs r)
    (extra : ∀ gate peer, Tracks rs [r] (label m gate peer)) :
    ∃ (ys : List (Rule B)) (peer : Rule B),
      Taken rs ys (n+10) ∧ Sum.inl 35508 ∉ peer.needs ∧
      (∀ t ∈ ys, Existing rs m take t ∨ Added rs peer t ∨ Cross rs t) ∧
      Tracks rs ys (label m (take pairGate) peer) := by
  obtain ⟨peer,l,valid,sep,off,added,notCross⟩ := nine_positions e pair all
  have mem : r ∈ rs := by
    obtain ⟨_,_,h⟩ := paid
    exact h.mem
  have new : r ∉ kept ++ l := fun h =>
    (List.mem_append.mp h).elim fresh (fun u => notCross r u paid)
  refine ⟨_,peer,(base.append valid sep).more mem new,off,?_,
    ((tracks peer).add (row_tracks e m _ added)).add (extra _ _)⟩
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact (List.mem_append.mp h).elim (fun u => .inl (all _ u))
      (fun v => .inr (.inl (added _ v)))
  exact .inr (.inr ((List.mem_singleton.mp h).symm ▸ paid))

end MedicalHarness.Unified.LayerCosts.Link
