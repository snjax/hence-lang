"""Orthographic sections of a trefoil tube for the landing page."""
from math import atan2, cos, degrees, hypot, pi, sin


def section(t):
    x, y = sin(t) + 2 * sin(2*t), 2 * cos(2*t) - cos(t)
    dx, dy = cos(t) + 4 * cos(2*t), sin(t) - 4 * sin(2*t)
    z, dz = -1.4 * sin(3*t), -4.2 * cos(3*t)
    # A circle normal to the tangent projects to an ellipse.
    angle = degrees(atan2(dy, dx)) + 90
    radius = 45 * abs(dz) / hypot(dx, dy, dz)
    return z, (f'<ellipse transform="translate({65*x:.1f} {65*y:.1f}) rotate({angle:.1f})" '
               f'rx="45" ry="{radius:.1f}"/>')


def trefoil():
    rings = sorted(section(2*pi*i/480) for i in range(480))
    return ('<svg viewBox="-253 -222 522 492" xmlns="http://www.w3.org/2000/svg">\n'
            '<g transform="rotate(14)" stroke="#beffef" stroke-width="1.29" fill="#182fbd">\n'
            + '\n'.join(ring for _, ring in rings) + '\n</g></svg>\n')
