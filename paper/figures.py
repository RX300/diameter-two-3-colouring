"""Regenerate the vector backgrounds used by diagrams.tex with ReportLab.
The TeX source places all labels in the same fonts as the article.
Both finished diagrams are provided, so this step is optional.
"""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab
from reportlab.lib.colors import HexColor

# No text is drawn here. A dynamic starting font avoids registering the
# default unembedded Type 1 font as an unused resource in the finished PDF.
pdfmetrics.registerFont(TTFont('GraphicBase', str(Path(reportlab.__file__).parent / 'fonts' / 'Vera.ttf')))

HERE = Path(__file__).resolve().parent
ink, quiet, line = '#173449', '#5D7380', '#A6B5BE'
teal, rust, blue = '#006858', '#A63F22', '#285594'
pale, white = '#E8F3EF', '#FFFFFF'


def sheet(name, w, h):
    c = Canvas(str(HERE / name), pagesize=(w,h), invariant=1, initialFontName='GraphicBase')
    c.setTitle(name)
    c.setAuthor('')
    c.setLineCap(1)
    c.setLineJoin(1)
    return c


def edge(c, x, y, col=quiet, lw=1.2):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(lw)
    c.line(*x, *y)


def dot(c, pos, radius, stroke, fill, lw=1):
    c.setLineWidth(lw)
    c.setStrokeColor(HexColor(stroke))
    c.setFillColor(HexColor(fill))
    c.circle(*pos, radius, stroke=1, fill=1)


def arrow(c, x, y):
    edge(c,(x-11,y),(x+11,y),line,1.1)
    edge(c,(x+6,y+3.2),(x+11,y),line,1.1)
    edge(c,(x+6,y-3.2),(x+11,y),line,1.1)


def cycle():
    c = sheet('cycle.pdf',432,113)
    for stage,x in enumerate((66,216,366)):
        pts = [(x+u, y) for u,y in ((0,93),(40,64),(25,17),(-25,17),(-40,64))]
        bad = [0,2,-1][stage]
        for i in range(5):
            edge(c,pts[i],pts[(i+1)%5],rust if i==bad else quiet,2.8 if i==bad else 1.15)
        for i,pos in enumerate(pts):
            fixed = (stage>=1 and i==0) or (stage==2 and i==2)
            if fixed:
                dot(c,pos,10,teal,teal)
                dot(c,pos,8,white,teal,0.46)
            elif stage==2:
                dot(c,pos,10,teal,pale)
            elif stage==1 and i in (1,4):
                dot(c,pos,10,line,white)
            else:
                dot(c,pos,10,blue,white,1.25)
    for x in (141,291):
        arrow(c,x,54)
    c.showPage()
    c.save()


def links():
    c = sheet('chains.pdf',432,128)
    pts = dict(a=(66,64), b=(366,64), t=(216,64),
               u=(148,110), e=(284,110), d=(148,18), v=(284,18))
    for x,y in ('at','tb','au','ue','eb','ad','dv','vb'):
        edge(c,pts[x],pts[y],quiet,1.4)
    for x,p in pts.items():
        stroke,fill = ((teal,teal) if x in 'uv' else
                       (rust,'#FAEEE6') if x in 'ab' else (blue,'#EAF1FB'))
        dot(c,p,14,white,white)
        dot(c,p,12,stroke,fill,1.3)
    c.showPage()
    c.save()


if __name__ == '__main__':
    cycle()
    links()
