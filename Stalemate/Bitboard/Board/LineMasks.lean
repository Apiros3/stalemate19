import Stalemate.Bitboard.Board.LinePaint
import Stalemate.Bitboard.Board.LineBytes
namespace BitSearch.Fast.Site
set_option maxHeartbeats 950000
structure Marked (b : Board) : Prop where
  ok : OK (line b)
  king : ∀ i, i<32 → (b.kind i=4 ↔ roy i=true)
  white : ∀ s, s<64 → bit b.w s=light (b.who s)
  black : ∀ s, s<64 → bit b.b s=dark (b.who s)
  ki : ∀ s, s<64 → bit b.ki s=roy (b.who s)

namespace Paint
variable {b : Board} {m : Move} {c : Nat}
def read (p : Nat × U × U × U) (s : Nat) :=
  (p.1,bit p.2.1 s,bit p.2.2.1 s,bit p.2.2.2 s)

def endMove (b : Board) (m : Move) (s : Nat) (f : Nat → Bool) (x : Bool) :=
  let a := flip x f m.id (mask b m) s
  if m.castle<32 then flip a f m.castle (sq (b.pos m.castle) ||| sq (rookTo m.dst)) s else a

theorem motion_read (h : Safe b m c) (law : Marked b) (s : Nat) (w bl k : U) :
    read (motionInk b m w bl k) s =
      (afterEP b m,endMove b m s light (bit w s),
        endMove b m s dark (bit bl s),endMove b m s roy (bit k s)) := by
  have mv := h.mover
  have id : (roy m.id=true) = (b.kind m.id=4) := propext (law.king _ mv).symm
  by_cases fort : m.castle<32
  · have r := (h.rook fort).2
    by_cases side : m.id<16
    · have ro := r.1.mp side
      simp [motionInk,read,castleInk,finishInk,endMove,flip,side,ro,fort,
        light,dark,show ¬16≤m.id by omega,show ¬16≤m.castle by omega,r.2,id,bit_xor] <;> split <;> simp [bit_xor]
    · have ro : ¬m.castle<16 := fun e => side (r.1.mpr e)
      simp [motionInk,read,castleInk,finishInk,endMove,flip,side,ro,fort,
        light,dark,show 16≤m.id by omega,show 16≤m.castle by omega,mv,r.2,id,bit_xor] <;> split <;> simp [bit_xor]
  · by_cases side : m.id<16
    · simp [motionInk,read,castleInk,finishInk,endMove,flip,side,fort,
        light,dark,show ¬16≤m.id by omega,id,bit_xor] <;> split <;> simp [bit_xor]
    · simp [motionInk,read,castleInk,finishInk,endMove,flip,side,fort,
        light,dark,show 16≤m.id by omega,mv,id,bit_xor] <;> split <;> simp [bit_xor]

theorem bits (h : Safe b m c) (law : Marked b) (pay s : Nat) :
    read (ink (b.make m pay)) s =
      (afterEP b m,shifted b m light (bit b.w s) s,shifted b m dark (bit b.b s) s,
        shifted b m roy (bit b.ki s) s) := by
  rw [all_ink h pay law.king,allInk]
  let update := fun (f : Nat → Bool) (x : U) =>
     if m.cap<32 then flip (bit x s) f m.cap (sq (b.pos m.cap)) s else bit x s
  change _ = (afterEP b m,endMove b m s light (update light b.w),
    endMove b m s dark (update dark b.b),endMove b m s roy (update roy b.ki))
  split
  · next cap =>
    have no := (h.taken cap).2.2.1
    dsimp only
    split
    · next on =>
      rw [motion_read h law]
      simp [update,cap,flip,light,dark,no,on,show ¬16≤m.cap by omega,bit_xor]
    · next notOn =>
      rw [motion_read h law]
      simp [update,cap,flip,light,dark,no,notOn,show 16≤m.cap by omega,bit_xor]
  · next no => rw [motion_read h law];simp [update,no]

end Paint
variable {b : Board} {m : Move} {c : Nat}

theorem Safe.marked (h : Safe b m c) (a : Marked b) (pay : Nat) : Marked (b.make m pay) := by
  have result (s : Nat) (hs : s<64) :
      bit (b.make m pay).w s = light ((b.make m pay).who s) ∧
      bit (b.make m pay).b s = dark ((b.make m pay).who s) ∧
      bit (b.make m pay).ki s = roy ((b.make m pay).who s) := by
    have d := Paint.bits h a pay s
    rw [a.white s hs,a.black s hs,a.ki s hs,←h.updated a.ok light rfl s,
      ←h.updated a.ok dark rfl s,←h.updated a.ok roy rfl s,←h.who pay hs] at d
    exact ⟨congrArg (fun p => p.2.1) d,congrArg (fun p => p.2.2.1) d,congrArg (fun p => p.2.2.2) d⟩
  refine ⟨h.valid a.ok pay,?_,fun s hs => (result s hs).1,fun s hs => (result s hs).2.1,
    fun s hs => (result s hs).2.2⟩
  intro i hi
  rw [h.kind pay hi,←a.king _ hi]
  split
  · next p =>
    obtain ⟨k,no⟩ := h.promo p.1
    rw [←p.2,k]; simp [no]
  · rfl

#print axioms Safe.marked
end BitSearch.Fast.Site
