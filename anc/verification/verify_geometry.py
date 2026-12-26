"""Interval checks for the local triangles in Appendix A."""
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
ctx.prec = 160
q = arb(1) / 50
lo, hi = (1 - q).sqrt(), (1 + q).sqrt()
angle = arb.pi() / 3
assert angle + 3*q < arb.pi()/2
sine = (angle - 3*q).sin()
radius = hi/(2*sine)
height = lo*sine
assert radius < arb("0.62") and height > arb("0.7")
assert 2*radius**2 < 1-q
assert 1-q-(1+q)/4 > (1+q)/4
print("Circumradius upper bound", radius.str(15))
print("Altitude lower bound", height.str(15))
# The quadratic upper bound is convex in the distance to the centre.
for r in (arb(13)/10, arb(14)/10):
    bound = r**2 + 1+q - 2*r*lo*((angle+3*q)/2).cos()
    assert bound < 1-q
    print("Squared distance to a neighbour at radius", r.str(3), "at most", bound.str(15))
print("GEOMETRY: ALL CHECKS PASSED")
