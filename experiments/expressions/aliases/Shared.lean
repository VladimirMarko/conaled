import Automatic

theorem agrees : AutoClient.compareOutput = AliasClients.check := rfl
theorem prints : AutoClient.displayOutput = AliasClients.display := rfl

theorem raw_policy (x y : Nat) : AliasClients.ambient (x, y) = y := rfl

theorem changed : AliasClients.ambient (2, 3) ≠ PairViews.fixed (2, 3) := by decide
