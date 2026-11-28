import random
import unittest
from product_certificate import add, multiply, polynomial, square_certificate, synthesize

# Fixed development cases. Expanded targets disclose no decomposition to either solver.
CASES = {
    'translated': '∀ (x : ℝ), 6*x ≤ x^2 + 9',
    'three_squares': '∀ (x y z : ℝ), 2*x*y + 2*y*z ≤ 2*x^2 + 3*y^2 + 2*z^2',
    'singular': '∀ (a b c : ℝ), 6*a*b + 12*b*c ≤ a^2 + 9*b^2 + 4*c^2 + 4*a*c',
    'quartic': '∀ (x y : ℝ), 6*x^2*y ≤ 2*x^4 + 5*y^2',
    'sextic': '∀ (x y z : ℝ), 4*x^3*y*z ≤ 4*x^6 + y^2*z^2',
}

class SquareTests(unittest.TestCase):
    def test_development(self):
        for name, statement in CASES.items():
            with self.subTest(name=name):
                self.assertIn('sq_nonneg', synthesize(statement)[-1])

    def test_generated_quadratics(self):
        rng = random.Random(4107)
        for _ in range(100):
            target = {}
            for _ in range(4):
                linear = {m: rng.randint(-6, 6) for m in [(), ('x',), ('y',), ('z',)]}
                target = add(target, multiply(linear, linear), rng.randint(1, 7))
            self.assertIsNotNone(square_certificate(target))

    def test_indefinite(self):
        for expr in ('x^2 + 4*x*y + y^2', 'x^2 - 2*x + 0', '-x^2', 'x*y'):
            self.assertIsNone(square_certificate(polynomial(expr, ['x', 'y'])))
