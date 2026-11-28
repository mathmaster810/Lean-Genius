import unittest
from product_certificate import synthesize

CASES = [
    ('triple', '∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ a*b*c'),
    ('interval', '∀ (x : ℝ), 2 ≤ x → x ≤ 5 → x^2 + 10 ≤ 7*x'),
    ('weighted', '∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ 3*x^2*y + 2*x*y^2'),
    ('shift', '∀ (s t u : ℝ), 1 ≤ s → t ≤ 4 → 0 ≤ u → 4*u + s*t*u ≤ 4*s*u + t*u'),
    ('fractional_weight', '∀ (x y : ℝ), 0 ≤ 2*x → 0 ≤ 3*y → 0 ≤ x*y'),
    ('false', '∀ (a b : ℝ), 0 ≤ a → 0 ≤ a*b'),
    ('outside', '∀ (p : Prop), p → p'),
]


class CertificateTests(unittest.TestCase):
    def test_search(self):
        for name, statement in CASES:
            with self.subTest(name=name):
                self.assertEqual(synthesize(statement) is not None, name not in ('false', 'outside'))

    def test_requires_real_products(self):
        self.assertIn('mul_nonneg', synthesize(CASES[0][1])[-1])
        self.assertIn('add_nonneg', synthesize(CASES[2][1])[-1])
