# When two headings suffice

Semiotic can trade an arrow for a chevron when the reader only needs the sign of the instantaneous change in separation. A chevron gives a closed sector with two integer boundary rays. The magnitude can be any positive value in the model. This experiment treats the plotted positions and velocity components as exact finite inputs.

Let d point from A to B. Add the projections of A’s velocity on d and B’s velocity on −d. This gives minus half the local derivative of the squared distance. A positive result means closing and a negative result means opening.

- `axial` and `diagonal` construct the nonnegative mixtures for the two sector shapes. `reflect` and `swap` cover their orientations.
- `closing_iff` proves that every compatible pair closes exactly when all four inward boundary projections are nonnegative and both rays of at least one sector are strictly inward. `opening_iff` gives the reverse criterion.
- For necessity, a boundary ray with a negative contribution can dominate any fixed positive contribution by scaling. If both sectors contain a ray with zero contribution, choosing those rays produces zero. `speed_matters` constructs two opposite signs with identical headings when the two inward contributions have opposing signs.

The runtime uses integer multiples of the smallest positive binary64 subnormal as a common unit. Rescaling clears denominators in the model. The proof does not verify floating-point estimation, the JavaScript conversion, glyph rasterization, the Rust subset search or human judgment. This proof describes the mathematical model independently of the pinned runtime receipt.

## Replaying the proof

With the lab’s Lean 4.36.0 kernel environment active, run the axiom audit, independent kernel replay and mutation checks from this directory.

```sh
bash check.sh
```

The experimental companion implementation lives under `experiments/semiotic-4/packages/static-host/src/motion-questions.ts` in Semiotic. From that experiment, build the static host, run `node --test packages/static-host/interaction.test.mjs` for the sign and boundary checks, then `node scripts/measure-motion-evidence.mjs` for the separate geometric comparison.
