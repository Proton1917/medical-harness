import MedicalHarness.Unified.LayerCosts.Cases.LinkBase
import MedicalHarness.Unified.LayerCosts.Cases.MData

/-! 27070 的两个目标、相反记录处的两个撤项点、39106 直接入口。
    这四种收费范围合计只要求一条未占用的律。 -/
namespace MedicalHarness.Unified.LayerCosts.Replay27070
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite Strong Link

local instance (xs : Terms) (x : Int) : Decidable (val xs x) :=
  inferInstanceAs (Decidable (x ∈ xs))

def d : Terms := [-38446,-35099,721,31900,33966,38031,38164]
def m : Terms := [-38446,-35099,721,31900,33966,34667,35114,35508,38031,38164]
def l : Terms := [-721,3289,16562,33836,34120,35863]
def t : Terms := [-721,3289,3515,16562,35863]
def w : Terms := [-24082,-721,1469,6434,37778,53140,54136,54137]
def fixW : Terms := [-24082,-721,1469,6434,37778,38452,53140,54136,54137]
def u : Terms := m ++ [-24082,1469,6434,37778,53140,54136,54137]
def off : Terms := d ++ [26891,33957]
def flank (v : Val Int) := v = val l ∨ v = val t

def arm (xs : Terms) (outs : List (Option Int)) : Arm :=
  ⟨xs,xs,outs,[],[],[(d,[34667,35114])]⟩
def home := arm m [none,some 34667,some 35114]
def west := arm l [none]
def east := arm t [none]
def lastArm : Arm := ⟨fixW,w,[none,some 38452],[[-721]],[],[]⟩
def menu : List (List Nat) :=
  [[26560,27071,27073,53688,27331],[39106],[39106],[39106]]

theorem arms : (areas[1]?.getD []) = [home,west,east,lastArm] := by rfl

private def tests : List Terms := [m,34667::d,35114::d,l,t,fixW,u,off]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem tested : tests.all (model laws) = true := by decide +kernel

private theorem ok (xs) (h : xs ∈ tests) : source (val xs) :=
  model_ok (List.all_eq_true.mp tested xs h)

private theorem incl {xs ys : Terms} (h : subset xs ys) : sub (val xs) (val ys) := by
  simp only [subset,List.all_eq_true,List.contains_iff_mem] at h
  exact h

private theorem down : ∀ s t, Replay.consistent t → sub s t → Replay.consistent s :=
  fun _ _ good le x hx nx => good x (le _ hx) (le _ nx)

private theorem fire {v : Val Int} {xs : Terms} {z : Int} {i : Nat}
    (atIndex : laws[i]? = some ⟨xs,some z⟩) (valid : source v) (on : contains v xs) : v z := by
  obtain ⟨a,h,ha⟩ := valid.2 _ (List.mem_of_getElem? atIndex) on
  exact (Option.some.inj h).symm ▸ ha

private theorem row : Row source d 35508 34667 35114 (val m) := by
  refine ⟨ok m (by decide),incl (by decide : subset d m),by decide,?_,?_,?_⟩
  · intro v hv bg hx
    have on : contains v ([31900,35508,38031,38164] : Terms) := by
      simp only [contains,List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl|rfl)
      · exact bg _ (by decide)
      · exact hx
      · exact bg _ (by decide)
      · exact bg _ (by decide)
    exact ⟨fire (i:=217) (by rfl) hv on,fire (i:=218) (by rfl) hv on⟩
  · exact ⟨_,ok (34667::d) (by decide),incl (by decide : subset d (34667::d)),by decide,by decide⟩
  · exact ⟨_,ok (35114::d) (by decide),incl (by decide : subset d (35114::d)),by decide,by decide⟩

private theorem only : ∀ x, val m x → x ∈ (35508::d) ∨ x = 34667 ∨ x = 35114 := by
  change ∀ x ∈ m, _
  decide

private theorem bad : ¬source (val w) := by
  intro hw
  have on : contains (val w) ([-24082,-721,1469,37778,53140,54137] : Terms) :=
    incl (by decide : subset [-24082,-721,1469,37778,53140,54137] w)
  exact (by decide : ¬val w 38452) (fire (i:=419) (by rfl) hw on)

private theorem fixed : source (put (val w) 38452) := by
  have same : put (val w) 38452 = val fixW := by
    funext x
    simp only [put,val,w,fixW,List.mem_cons,List.not_mem_nil,or_false]
    simp only [or_left_comm,or_comm]
  rw [same]
  exact ok _ (by decide)

private theorem rest : sub (erase (val w) (-721)) (val u) := by
  have h : ∀ x ∈ w, x ≠ -721 → x ∈ u := by decide
  exact fun x hx => h x hx.1 hx.2


variable {B : Type} {rs kept : List (Rule B)} {hidden : Val B → Prop} {r : Rule B}

private theorem charged (e : Exact rs source Replay.consistent hidden)
    (mem : r ∈ rs) {xs : Terms} (good : source (val xs)) {outs : List (Option Int)}
    (on : contains (ext rs (val xs)) r.needs)
    {z : Int ⊕ B} (force : forces rs source hidden d 34667 35114 z)
    (hit : z ∈ r.needs ∨ r.gives = some z)
    (output : ∃ a, r.gives = some a ∧ kind a ∈ outs) :
    Pays source rs (arm xs outs).range r := by
  obtain ⟨a,g,kindOk⟩ := output
  refine ⟨mem,good,on,(body.mp on).1,⟨a,g,kindOk,by simp [arm,Arm.range]⟩,
    by simp [arm,Arm.range],?_⟩
  intro p hp v valid bg trigger
  obtain rfl := List.mem_singleton.mp hp
  have both := force_step e mem force hit valid (show contains v d from bg) trigger
  intro x hx
  change x ∈ ([34667,35114] : Terms) at hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact both.1
  obtain rfl := List.mem_singleton.mp h
  exact both.2

private theorem main_range (e : Exact rs source Replay.consistent hidden)
    (used : paid rs source hidden d 35508 34667 35114 r) (out : goal 34667 35114 r) :
    Pays source rs home.range r := by
  obtain ⟨mem,use,z,read,force⟩ := used
  refine charged e mem row.model (fun x hx => (closed e row down).2.2 x (use x hx))
    force (.inl read) ?_
  rcases out with left|right|⟨y,h⟩
  · exact ⟨_,left,by simp [kind]⟩
  · exact ⟨_,right,by simp [kind]⟩
  · exact ⟨_,h,by simp [kind]⟩

private theorem side_range (e : Exact rs source Replay.consistent hidden) (mem : r ∈ rs)
    (used : supplies rs (val m) flank (forces rs source hidden d 34667 35114) r) :
    Pays source rs west.range r ∨ Pays source rs east.range r := by
  obtain ⟨v,side,vis,hid,z,out,force,_⟩ := used
  rcases side with rfl|rfl
  · exact .inl (charged e mem (ok l (by decide)) (body.mpr ⟨vis,hid⟩) force (.inr out)
      ⟨_,out,by simp [kind]⟩)
  · exact .inr (charged e mem (ok t (by decide)) (body.mpr ⟨vis,hid⟩) force (.inr out)
      ⟨_,out,by simp [kind]⟩)

private theorem last_range (mem : r ∈ rs) (used : direct rs (val w) (-721) 38452 r) :
    Pays source rs lastArm.range r := by
  obtain ⟨front,back,key,out⟩ := used
  have le := incl (by decide : subset w fixW)
  refine ⟨mem,ok fixW (by decide),body.mpr ⟨fun x h => le x (front x h),
      fun y h => h_mono rs le y (back y h)⟩,front,?_,?_,by simp [lastArm,Arm.range]⟩
  · rcases out with h|⟨y,h⟩
    · exact ⟨_,h,by simp [lastArm,Arm.range,kind],by simp [lastArm,Arm.range]⟩
    · exact ⟨_,h,by simp [lastArm,Arm.range,kind],by simp [lastArm,Arm.range]⟩
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨_,List.mem_singleton_self _,key⟩

/-- 拒绝点 53688 可直读 34667，但这项不够强。其余显前件和全部隐前件
    都能在撤去 34667 后取得，再加背景时仍可缺 35114。 -/
private theorem avoid_dead (e : Exact rs source Replay.consistent hidden)
    (read : vis r (val [-38446,-35099,26891,33957,34667]))
    (near : hid r (H rs (val [-38446,-35099,26891,33957])))
    (used : paid rs source hidden d 35508 34667 35114 r) : False := by
  obtain ⟨z,hz,force⟩ := used.2.2
  cases z with
  | inl x =>
    have bound : ∀ x ∈ ([-38446,-35099,26891,33957,34667] : Terms), x = 34667 ∨ x ∈ off :=
      by decide
    rcases bound x (read x hz) with rfl|on
    · obtain ⟨v,good,bg,left,right⟩ := row.left
      obtain ⟨_,b,leg,sat⟩ := (e.iff _).mp good
      exact right (force v b good bg leg sat left).2
    · have good := ok off (by decide)
      obtain ⟨_,b,leg,sat⟩ := (e.iff _).mp good
      exact (by decide : ¬val off 35114)
        (force _ b good (incl (by decide : subset d off)) leg sat on).2
  | inr x =>
    have good := ok off (by decide)
    obtain ⟨_,b,leg,sat⟩ := (e.iff _).mp good
    have below := incl (by decide : subset [-38446,-35099,26891,33957] off)
    exact (by decide : ¬val off 35114)
      (force _ b good (incl (by decide : subset d off)) leg sat
        (h_sound sat x (h_mono rs below _ (near x hz)))).2


/-- 两个试验点各自撤去指定项，不合并含相反记录的可见模型。 -/
private theorem nearby {p : M409.Point} (a : p.Paid rs r)
    (h₁ : p.id ≠ 25404) (h₂ : p.id ≠ 26852) (h₃ : p.id ≠ 27040)
    (key : p.key ≠ 0)
    (both : ∀ x ∈ p.w, x ∈ m → x ∈ d)
    (sub₁ : ∀ x ∈ p.w, x ≠ p.key → x ∈ p.off)
    (sub₂ : ∀ x ∈ p.off, x ∈ p.w ∧ x ≠ p.key)
    (side : flank (val p.off)) :
    neighbor rs (val m) d flank r := by
  refine ⟨p.probe,a.pays.1,a.near h₁ h₂ h₃,both,val p.off,side,.inr ⟨p.key,⟨key,rfl⟩,?_⟩⟩
  funext x
  exact propext ⟨sub₂ x,fun h => sub₁ x h.1 h.2⟩

private theorem main_old (e : Exact rs source Replay.consistent hidden)
    (a : M409.Assignment rs) (second : Rule B)
    (overlap : Only rs kept (fun i => if i = 27331 then second else a.pick i) 1 menu)
    (used : paid rs source hidden d 35508 34667 35114 r) (out : goal 34667 35114 r)
    (old : r ∈ kept) :
    r = a.pick 27071 ∨ r = second ∨ neighbor rs (val m) d flank r := by
  obtain ⟨i,mi,eq⟩ := overlap 0 r old _ rfl (main_range e used out)
  change i ∈ [26560,27071,27073,53688,27331] at mi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl
  · change a.pick 26560 = r at eq
    subst r
    exact .inr (.inr (nearby (a.paid 26560 (by decide +kernel)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)))
  · exact .inl eq.symm
  · change a.pick 27073 = r at eq
    subst r
    exact .inr (.inr (nearby (a.paid 27073 (by decide +kernel)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr rfl)))
  · change a.pick 53688 = r at eq
    subst r
    have z := a.paid 53688 (by decide +kernel)
    exact False.elim (avoid_dead e z.pays.1.1 (z.off_on (by decide)) used)
  · exact .inr (.inl eq.symm)

private theorem other_old (a : M409.Assignment rs) (second : Rule B)
    (overlap : Only rs kept (fun i => if i = 27331 then second else a.pick i) 1 menu)
    (old : r ∈ kept)
    (out : Pays source rs west.range r ∨ Pays source rs east.range r ∨
      Pays source rs lastArm.range r) :
    r = a.pick 39106 := by
  have h : ∃ i ∈ [39106], (if i = 27331 then second else a.pick i) = r := by
    rcases out with left|right|last
    · exact overlap 1 r old _ rfl left
    · exact overlap 2 r old _ rfl right
    · exact overlap 3 r old _ rfl last
  obtain ⟨i,hi,eq⟩ := h
  obtain rfl := List.mem_singleton.mp hi
  exact eq.symm

/-- 在同一份 409 位分配上，假定保留名单的范围限制已核实。
    27331 的第二个双结论位置只需不能直读 35508。 -/
theorem build (e : Exact rs source Replay.consistent hidden)
    (a : M409.Assignment rs) (second : Rule B) (cannot : Sum.inl 35508 ∉ second.needs)
    (overlap : Only rs kept (fun i => if i = 27331 then second else a.pick i) 1 menu) :
    Entry rs kept 1 1 := by
  have leg := down (val w) (val fixW) (ok fixW (by decide)).1 (incl (by decide))
  obtain ⟨r,mem,fresh,which⟩ := replay_extra down e row only (· ∈ kept) flank
    (a.pick 27071) second (a.pick 39106) cannot (val w) (val u) (-721) 38452
    bad leg fixed (ok u (by decide)) (by decide) rest (incl (by decide))
    (fun _ use out old => main_old e a second overlap use out old)
    (fun _ mem use old => other_old a second overlap old
      ((side_range e mem use).imp_right Or.inl))
    (fun _ mem use old => other_old a second overlap old (.inr (.inr (last_range mem use))))
  refine ⟨⟨ranges 1,[r],[],1⟩,⟨by simp,?_,?_,Nat.le_refl 1⟩,rfl,rfl⟩
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    change ∃ s ∈ ranges 1, Pays source rs s q
    rw [ranges,arms]
    rcases which with ⟨use,out⟩|side|direct
    · exact ⟨_,.head _,main_range e use out⟩
    · rcases side_range e mem side with h|h
      · exact ⟨_,.tail _ (.head _),h⟩
      · exact ⟨_,.tail _ (.tail _ (.head _)),h⟩
    · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),last_range mem direct⟩
  · intro q hq old
    exact (fresh ((List.mem_singleton.mp hq) ▸ old)).elim


/-- 27331 已计的双结论位置在其原行上触发，读不到本组入口。
    加上该行的背景，两个撤项模型仍各自可缺目标。 -/
def peer : Arm :=
  let xs := [3289,16562,34667,35114,35863,38066]
  ⟨xs,xs,[none,some 34667,some 35114],[],[],[([3289,16562,35863],[34667,35114])]⟩

theorem cannot (pay : Pays source rs peer.range r) : Sum.inl 35508 ∉ r.needs :=
  fun h => (by decide : (35508 : Int) ∉ peer.allowed) (pay.inputs _ h)

theorem peer_only (e : Exact rs source Replay.consistent hidden)
    (a : M409.Assignment rs) (pay : Pays source rs peer.range r) :
    Only rs [r] (fun i => if i = 27331 then r else a.pick i) 1 menu := by
  have valid : ∀ v ∈ [l,t], source (val v) := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact ok _ (by decide)
    obtain rfl := List.mem_singleton.mp h
    exact ok _ (by decide)
  intro j q hq s get used
  obtain rfl := List.mem_singleton.mp hq
  rw [ranges,arms] at get
  match j with
  | 0 => exact ⟨27331,by decide,rfl⟩
  | 1 =>
    obtain rfl := Option.some.inj (show some west.range = some s from get)
    exact (separate e (check_ok valid (by decide : check [l,t] peer west)) pay used rfl).elim
  | 2 =>
    obtain rfl := Option.some.inj (show some east.range = some s from get)
    exact (separate e (check_ok valid (by decide : check [l,t] peer east)) pay used rfl).elim
  | 3 =>
    obtain rfl := Option.some.inj (show some lastArm.range = some s from get)
    exact (separate e (check_ok valid (by decide : check [l,t] peer lastArm)) pay used rfl).elim
  | j+4 => simp at get

end MedicalHarness.Unified.LayerCosts.Replay27070
