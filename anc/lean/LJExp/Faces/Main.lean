import LJExp.Faces.Mean

/-!
# Area term of the finite-volume comparison

`square_area` applies to any collection of passing centres, `all_good_area`
to the set-valued test, and `finset_area` to a finite set in a half-open
square. The empty-circle and multiplicity proofs only use individual stars.

`at_density` gives the `rT` normalisation. `area_linear` and
`radial_coefficient` give the geometric first variation in `eq:arealinear`.
`J_eq` relates complete corners to the union of mutually neighbouring
triangles. `trimmed_comparison` and `labelled_comparison` give the area and
strain estimates after the marked deletion in the proof of `eq:reward`.
The centred vibrational integral in `eq:compare` is a separate estimate.
-/
