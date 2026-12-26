# Process Sankey inventory and sweep

A transfer leaves at its start and arrives at its end. At one timestamp all arrivals settle before any departures. A lane holds its opening stock plus the sum of signed events so far. A quantity in transit belongs to the ribbon alone.

`scan_minimum` proves the scan of all signed prefixes, including zero, finds the least feasible opening. `peak_minimum` includes transient stock needed to attach same-time ports. `leastCapacity` proves the sum of these peaks is attainable and minimal among separate, fixed-height lanes for the given event order, even allowing arbitrary nonnegative slack. `maximumScale` certifies the common scale saturating a given positive capacity. The runtime reserves a quarter of the plot for spacing. This fraction is a design choice. Empty input has no value scale to maximize.

For fixed event order, occupied lane envelopes and port order, `first`, `extend` and `optimalTravel` prove that projecting an interval of optimal offsets forward then choosing the closest predecessor backward minimizes total absolute vertical travel of held blocks. At each boundary the slack is peak minus available. The shift between boundaries is the amount departing above the held block less the amount arriving above it next time. A zero balance breaks the run. Offsets are in whole stock units. This is an unweighted movement objective. Transfers to other stations are excluded.

For each strip, normalize elapsed time to 0 through 1 and subtract the initial height. With final displacement d, the centerline is d times 3t² − 2t³. The Bézier control times are thirds. `bezier_hit` identifies the parameter with time and `sweep` bounds the ordinate. `verticalWidth` proves exact vertical thickness, independent of slope. This measures quantity at a time slice.

`minimumBending` minimizes the integral of squared vertical acceleration, represented by its exact cubic segment cost, over every finite C¹ piecewise cubic interpolant with rational knots, heights, velocities and costs and horizontal end tangents. Each span satisfies a lower bound given by a difference of potentials. Summing cancels the internal terms. The single sweep attains 12d². `hermiteCost` proves the polynomial identity with the termwise antiderivative. This is a rational algebraic model. The theorem does not rank lane orders, optimize arc length, bound crossings of the curves or prove anything about pixel rounding.

## Reproduce

With the pinned Lean environment active in a combined candidate workspace, run the following from `experiments/semiotic-4`.

```sh
cargo build --release --locked -p semiotic4-network
python3 verification/network/check_process_inventory.py target/release/semiotic4-network
```

Pass `--stdin` to supply one process author request per line. The checker orders events from the submitted data, compares every level with the selected scene and asks Lean to reduce the exact scan against the runtime's opening, peak and closing. The model is proved universally. The replay ties particular Rust outputs to it. Rust memory safety, floating-point geometry and renderer code are outside the formal result. The older ProcessClearance proofs still concern the straight reference drawing used to compare lane orders.
