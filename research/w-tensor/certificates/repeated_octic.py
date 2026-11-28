"""Two coefficient tables indexed by simple algebraic roots on four sheets.

At a root x of E the two octic vectors are (1,x) and (b,n), with coefficient
-1/(g W E'). This data specifies the atoms and performs no rank search.
"""


def sheet(x, sign, reciprocal, epsilon):
    n, b = (sign, x) if reciprocal else (sign*x, 1)
    g = (x*x - 1)**2
    q = (x*x + 1)**2
    numerator = q * (1 + x*x) * (n*n + b*b)
    denominator = g * (x - 2)**2 * (n - 2*b)**2
    wronskian = 8*n*b*(n**4 - b**4)
    return numerator - epsilon*denominator, b, n, g*wronskian
