"""Optional local PDF inspection. Requires pypdfium2 and Pillow."""
from pathlib import Path
import hashlib,re
import pypdfium2 as pdfium
import PIL
from PIL import Image, ImageDraw, ImageOps
root=Path(__file__).resolve().parents[1]
src=root/'manuscript'
scratch=root/'work'/'pages'
scratch.mkdir(parents=True,exist_ok=True)
if not __debug__:raise SystemExit("Do not use -O")
log=(src/'paper.log').read_text()
assert not re.search(r'Warning:|[Oo]verfull|[Uu]nderfull|Undefined control|Missing character|^!',log,re.M)
print('TeX log clean. No overfull/underfull boxes, warnings, missing glyph reports or unresolved references.')
f=src/'paper.pdf'
print('PDF SHA256',hashlib.sha256(f.read_bytes()).hexdigest())
print('pypdfium2',pdfium.PYPDFIUM_INFO,'Pillow',PIL.__version__)
doc=pdfium.PdfDocument(f)
print('PDF metadata',doc.get_metadata_dict()['Title'])
print('Page count',len(doc))
heads=[b.get_title() for b in doc.get_toc() if b.level==0]
print('Top-level bookmarks',len(heads))
assert len(heads)>=13
assert len(doc)>=30
transcript=[]
sheet=Image.new('RGB',(6*230,6*338),'#d9dfe5')
for i,page in enumerate(doc):
    tp=page.get_textpage()
    t=tp.get_text_bounded()
    assert len(t)>100 and '??' not in t
    transcript.append(t)
    tp.close()
    bmp=page.render(scale=1.5)
    im=bmp.to_pil().convert('RGB')
    bmp.close()
    bounds=ImageOps.invert(im.convert('L')).getbbox()
    x,y,r,b=bounds
    assert x>=35 and y>=20 and r<im.width-25 and b<im.height-15, (i+1,bounds)
    print('Page %02d  %d x %d  ink %s  characters %d'%(i+1,im.width,im.height,bounds,len(t)))
    im.save(scratch/f'page-{i+1:02d}.png')
    im.thumbnail((222,317),Image.Resampling.LANCZOS)
    j=i%36
    sheet.paste(im,((j%6)*230+4,(j//6)*338+3))
    ImageDraw.Draw(sheet).text(((j%6)*230+106,(j//6)*338+319),str(i+1),fill='black')
    if j==35 or i==len(doc)-1:
        sheet.save(scratch/f'sheet-{i//36}.png')
        sheet=Image.new('RGB',(6*230,6*338),'#d9dfe5')
    page.close()
doc.close()
t='\n\n'.join(transcript)
(scratch/'transcript.txt').write_text(t)
for s in ['10050089.384351','10050089.384352','(T2)','(T3)','(W1)','(M4)','(S5)','(D0)','(D1)','(O2)','Use of AI','References']:
    assert s in t, s
print('All pages rendered. Key tags, decimal endpoints, AI note and references recovered.')
