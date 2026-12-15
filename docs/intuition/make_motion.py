"""Simulate batches of Pareto radii and compare the exact and bounded hit rates.

Run python make_motion.py with Python 3 and Pillow installed.
The animation is saved beside this script.
"""

from functools import lru_cache
import math
import random
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, S = 840, 420, 2
NAVY = "#0B192B"
WHITE, MUTED = "#F5F1E8", "#ACC1D3"
TEAL, GOLD, CORAL = "#42DFCD", "#FFC85C", "#FF8978"
GRID, GUIDE = "#213950", "#526E86"


@lru_cache(maxsize=None)
def font(size, face):
    options = {
        "text": ("segoeui.ttf", "DejaVuSans.ttf"),
        "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "mono": ("consola.ttf", "DejaVuSansMono.ttf"),
    }
    windows, portable = options[face]
    for name in (Path("C:/Windows/Fonts") / windows, portable,
                 Path("/usr/share/fonts/truetype/dejavu") / portable):
        try:
            return ImageFont.truetype(str(name), S * size)
        except OSError:
            pass
    return ImageFont.load_default(size=S * size)


def palette():
    # Keep the same shades on every frame, including antialiased edges.
    colors = [NAVY, GRID, GUIDE, MUTED, WHITE, GOLD, TEAL, CORAL,
              "#123F4C", "#3A2C39", "#2B455A", "#604352", "#26717C"]
    rgb = [bytes.fromhex(color[1:]) for color in colors]
    shades = list(rgb)
    for color in rgb[1:]:
        shades.extend(bytes(round(a + (b-a)*t/16) for a, b in zip(rgb[0], color))
                      for t in range(1, 16))
    result = Image.new("P", (1, 1))
    result.putpalette(b"".join(shades))
    return result


PALETTE = palette()


class Canvas:
    def __init__(self):
        self.image = Image.new("RGB", (W * S, H * S), NAVY)
        self.draw = ImageDraw.Draw(self.image)

    def label(self, x, y, value, size=18, color=WHITE, face="text", anchor="lm"):
        self.draw.text((S*x, S*y), value, font=font(size, face),
                       anchor=anchor, fill=color)

    def line(self, points, color=GRID, width=1):
        self.draw.line([(S*x, S*y) for x, y in points], fill=color,
                       width=round(S*width), joint="curve")

    def box(self, x, y, u, v, color):
        self.draw.rectangle((S*x, S*y, S*u, S*v), fill=color)

    def dot(self, x, y, radius, color):
        self.draw.ellipse((S*(x-radius), S*(y-radius), S*(x+radius),
                           S*(y+radius)), fill=color)

    def finish(self):
        image = self.image.resize((W, H), Image.Resampling.LANCZOS)
        return image.quantize(palette=PALETTE, dither=Image.Dither.NONE)


COUNT = 96
N = 100
BATCHES = 200
rng = random.Random(261200918)
MAXIMA = [max(1 / (1 - rng.random()) for _ in range(N))
          for _ in range(BATCHES)]


def probability(r):
    # Complement of the probability that every independent radius is below r.
    return -math.expm1(N * math.log1p(-1 / r))


def xpos(r):
    return 463 + 160 * (math.log10(r) - 2)


def ypos(p):
    return 299 - 163 * p


def frame(i):
    c = Canvas()
    threshold = round(10 ** (3 - math.cos(math.tau * i / COUNT)))
    chance = probability(threshold)
    bound = N / threshold
    assert 0 < chance <= bound <= 1

    c.label(32, 36, "How often does a sample reach the tail?", 25, WHITE, "bold")
    c.label(808, 38, f"R = {threshold:,}", 22, GOLD, "mono", "rm")
    c.line([(32, 68), (808, 68)])
    c.label(32, 99, "200 batches of 100 draws", 20, WHITE, "bold")
    c.label(425, 99, "Chance of at least one hit", 20, WHITE, "bold")
    c.line([(393, 90), (393, 392)])
    hits = 0
    for j, peak in enumerate(MAXIMA):
        x, y = 41 + 17 * (j % 20), 137 + 18 * (j // 20)
        if peak >= threshold:
            c.dot(x, y, 6, TEAL)
            hits += 1
        else:
            c.dot(x, y, 4.5, GUIDE)
    c.dot(41, 351, 6, TEAL)
    c.dot(41, 385, 4.5, GUIDE)
    c.label(58, 350, "Reached R", 18, TEAL)
    c.label(58, 384, "Stayed below R", 18, MUTED)
    c.label(366, 351, f"{hits} / 200", 19, TEAL, "mono", "rm")
    c.label(366, 385, f"{BATCHES-hits} / 200", 19, MUTED, "mono", "rm")

    for p in (0, 0.5, 1):
        c.line([(463, ypos(p)), (783, ypos(p))])
        c.label(453, ypos(p), f"{p:.0%}", 15, MUTED, "mono", "rm")
    for r in (100, 1000, 10000):
        c.line([(xpos(r), 136), (xpos(r), 299)])
        c.label(xpos(r), 318, f"{r:,}", 15, MUTED, "mono", "mm")
    rs = [10 ** (2 + j/160) for j in range(321)]
    c.line([(xpos(r), ypos(N/r)) for r in rs], CORAL, 2.5)
    c.line([(xpos(r), ypos(probability(r))) for r in rs], TEAL, 3)
    x = xpos(threshold)
    c.line([(x, 129), (x, 305)], GOLD, 1.5)
    c.dot(x, ypos(bound), 6, CORAL)
    c.dot(x, ypos(chance), 5, TEAL)
    c.label(425, 351, "Exact chance", 18, TEAL)
    c.label(425, 385, "Upper bound   100 / R", 18, CORAL)
    c.label(806, 351, f"{chance:.2%}", 19, TEAL, "mono", "rm")
    c.label(806, 385, f"{bound:.2%}", 19, CORAL, "mono", "rm")
    return c.finish()

if __name__ == "__main__":
    frames = [frame(i) for i in range(COUNT)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=90, loop=0, optimize=True)
