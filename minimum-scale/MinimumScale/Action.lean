import CollapseFromObservation.TripsWholeTurn

/-!
# The least action reading and its calibration

HINT, msg_864, 30 November 2026: "It's also based on the planks constant."
The 7 November standing ruling supplies CAL. TRIP-1 compares the reading J
on one turn of action 2πJ. Applying its result to a packet action Q requires
the positive packet's own cycle to have J = Q.
-/

namespace MinimumScale.Action

open CollapseFromObservation CollapseFromObservation.Trips Real Set Filter Topology

/-- GT G21 on C-LIFT and C-DOMAIN. The first sector passes the mathematical closing. -/
theorem least_sector {s : ℝ} (hs : 0 < s) :
    IsLeast {Q : ℝ | 0 < Q ∧ WholeTurn s Q} s := by
  refine ⟨⟨hs, (wholeTurn_iff hs.ne').mpr ⟨1, by simp⟩⟩, ?_⟩
  exact fun Q hQ => wholeTurn_pos_ge hs hQ.1 hQ.2

/-- Arithmetic on two independently closing endpoints, including decreasing action. -/
theorem action_difference {s Q R : ℝ} (hs : 0 < s) (hQ : WholeTurn s Q)
    (hR : WholeTurn s R) (hd : R ≠ Q) : s ≤ |R - Q| := by
  obtain ⟨n, rfl⟩ := (wholeTurn_iff hs.ne').mp hQ
  obtain ⟨m, rfl⟩ := (wholeTurn_iff hs.ne').mp hR
  have hmn : m - n ≠ 0 := by
    intro he
    exact hd (by rw [sub_eq_zero.mp he])
  have hwhole : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
    have hp : (0 : ℤ) < |m - n| := abs_pos.mpr hmn
    exact_mod_cast (show (1 : ℤ) ≤ |m - n| from hp)
  rw [← sub_mul, abs_mul, abs_of_pos hs]
  push_cast at hwhole
  exact le_mul_of_one_le_left hs.le hwhole

/-- The positive readings supported by the mathematical TRIP-1 experiment. -/
def tripReadings (s : ℝ) : Set ℝ :=
  {J | 0 < J ∧ ∃ R : TripRoutes, TripPhase s (2 * π * J) R ∧ R.WaveExists}

theorem trip_least {s : ℝ} (hs : 0 < s) : IsLeast (tripReadings s) s := by
  have h1 := (least_sector hs).1.2
  have factor : Complex.exp ((((2 * π * s) / s : ℝ) : ℂ) * Complex.I) = 1 :=
    (tripFactor_eq s s).trans ((turnFactor_div_eq_one_iff s s).mpr h1)
  have hr : TripPhase s (2 * π * s) returnRoutes := by
    unfold TripPhase
    rw [factor]
    exact returnRoutes_eachTrip
  refine ⟨⟨hs, returnRoutes, hr, (wave_exists_iff_wholeTurn hr).mpr h1⟩, ?_⟩
  rintro J ⟨hJ, R, hp, hw⟩
  exact (least_sector hs).2 ⟨hJ, (wave_exists_iff_wholeTurn hp).mp hw⟩

/-- Identifying the complete positive spectra and their primitive reading fixes TRIP-1's s.
This identification has to be made for the same action and same family. -/
theorem unit_from_common_floor {s hbar : ℝ} (hs : 0 < s) (anchored : Set ℝ)
    (hcal : IsLeast anchored hbar) (hsame : tripReadings s = anchored) : s = hbar :=
  (hsame ▸ trip_least hs : IsLeast anchored s).unique hcal

/-- A1 on the TRIP-1 route, for the particular complete packet and calibrated cycle.
The signed electric return alone supplies no equality between I_q and J_q. -/
theorem calibrated_packet {s hbar J Q : ℝ} {R : TripRoutes}
    (hs : 0 < s) (hpositive : 0 < Q) (hcycle : J = Q) (hcal : s = hbar)
    (hphase : TripPhase s (2 * π * J) R) (hw : R.WaveExists) :
    (∃ n : ℕ+, Q = (n : ℝ) * hbar) ∧ hbar ≤ Q := by
  subst J hbar
  have hturn := (wave_exists_iff_wholeTurn hphase).mp hw
  obtain ⟨n, hn⟩ := (wholeTurn_iff_nat hs hpositive.le).mp hturn
  have hnpos : 0 < n := by
    by_contra! hz
    have he : n = 0 := Nat.eq_zero_of_le_zero hz
    simp [he] at hn
    linarith
  exact ⟨⟨⟨n, hnpos⟩, hn⟩, wholeTurn_pos_ge hs hpositive hturn⟩

/-- The equal-weight mean on the 2N signed trips −N,…,−1,0,…,N−1.
The extra factor shifts the second TRIP-1 sum by one index. -/
noncomputable def signedTripMean (x : ℝ) (N : ℕ) : ℂ :=
  (tripAvg x N + turnFactor (-x) * tripAvg (-x) N) / 2

open Classical in
/-- The opposite orientations have the same integer selection. Interpreting these
formal trips as the two physical histories requires a registered cycle and phase. -/
theorem signed_trip_limit (x : ℝ) :
    Tendsto (signedTripMean x) atTop (𝓝 (if ∃ m : ℤ, x = m then 1 else 0)) := by
  change Tendsto (fun N => (tripAvg x N + turnFactor (-x) * tripAvg (-x) N) / 2) atTop _
  have hn : (∃ m : ℤ, -x = m) ↔ ∃ m : ℤ, x = m := by
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨-m, by push_cast; linarith⟩
    · rintro ⟨m, hm⟩
      exact ⟨-m, by push_cast; linarith⟩
  have h := ((tendsto_tripAvg x).add
    ((tendsto_const_nhds (x := turnFactor (-x))).mul (tendsto_tripAvg (-x)))).div_const 2
  by_cases hi : ∃ m : ℤ, x = m
  · have hf := (turnFactor_eq_one_iff (-x)).mpr (hn.mpr hi)
    simpa [signedTripMean, hi, hn.mpr hi, hf] using h
  · simpa [signedTripMean, hi, hn.not.mpr hi] using h

/-- Rescaling both the turn reading and its unit preserves the complete TRIP-PHASE
predicate for the very same routes. Trip data by themselves supply no SI calibration. -/
theorem trip_scale (R : TripRoutes) (s J : ℝ) {d : ℝ} (hd : 0 < d) :
    TripPhase (d * s) (2 * π * (d * J)) R ↔ TripPhase s (2 * π * J) R := by
  unfold TripPhase
  rw [show 2 * π * (d * J) / (d * s) = 2 * π * J / s by
    rw [show 2 * π * (d * J) = d * (2 * π * J) by ring, mul_div_mul_left _ _ hd.ne']]

end MinimumScale.Action
