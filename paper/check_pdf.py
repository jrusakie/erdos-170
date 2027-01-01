#!/usr/bin/env python3
"""Check internal PDF destinations, bookmarks and edition metadata offline.

Use the environment in paper/requirements.txt. No URL is fetched.
"""
import argparse
import re
import pypdfium2 as pdfium
from hashlib import sha256
from pathlib import Path
from urllib.parse import urlparse
from pdfminer.pdfparser import PDFParser
from pdfminer.pdfdocument import PDFDocument, PDFDestinationNotFound, PDFNoOutlines
from pdfminer.pdftypes import resolve1
from pdfminer.pdfpage import PDFPage
from pdfminer.utils import decode_text

TITLE = 'An exact characterization of the restricted sparse-ruler constant (Erdős problem 170)'
AUTHOR = 'Juan Rusakiewicz Serna'
MAIL = 'juan@rusakiewicz.com'
ORCID = 'https://orcid.org/0009-0005-3830-8689'


def need(valid, message):
    if not valid:
        raise ValueError(message)


source = Path(__file__).resolve().parent
RUNNING = 'J. Rusakiewicz Serna The restricted sparse-ruler constant'
OPENING = 'Preprint'
MANUSCRIPT_DATE = '1 January 2027'
REVIEW = 'https://erdosproblemaday.com/submission/frwc5c'


def from_aux(text):
    rows = re.findall(r'^\\newlabel\{([^}]+)\}\{\{(.*?)\}\{(\d+)\}\{.*\}\{([^{}]+)\}\{\}\}',
                      text, re.M)
    need(len(rows) == text.count('\\newlabel{') == 839, 'labels in constant.aux')
    return ''.join('\t'.join(entry)+'\n' for entry in sorted(rows))


def destinations(folder):
    expected = (source/'anchors.tsv').read_bytes().decode('ascii')
    aux = folder/'constant.aux'
    if aux.exists():
        need(from_aux(aux.read_text('ascii')) == expected, 'compiled labels differ from anchors.tsv')
    names = [name for f in source.rglob('*.tex')
             for name in re.findall(r'\\label\{([^}]+)\}',f.read_text('ascii'))]
    rows = [r.split('\t') for r in expected.splitlines()]
    need(len(names) == len(set(names)) == len(rows) == 839 and
         sorted(names) == [r[0] for r in rows] and len(set(r[3] for r in rows))==839, 'label inventory')
    return rows


def check_commands(text, short):
    # TeX ligatures can silently turn two ASCII hyphens into a single dash.
    # Check extracted text, including inline options and the command table.
    expected = {4: 'digits controls'} if short else {
        6: 'only', 61: 'digits digits', 63: 'claim', 66: 'controls control',
        68: 'fresh',
        70: 'check full clean only controls controls controls digits project sections',
        82: 'controls', 111: 'controls', 114: 'controls first', 138: 'paper',
        164: 'scalars', 215: 'digits controls controls controls controls',
        236: 'schedule', 240: 'controls',
    }
    for page, content in enumerate(text, 1):
        wanted = ['--'+x for x in expected.get(page, '').split()]
        got = re.findall(r'--[a-z]+', content)
        need(got == wanted, 'command options on page '+str(page))
    commands = {4: ['python3 -IB constant.py --digits 100',
                    'python3 -IB checks/precision.py --controls']} if short else {
        6: ['python3 verify.py validate --only GROUP'],
        70: ['python3 verify.py validate --full --clean',
             'python3 verify.py validate --only GROUP'],
        215: ['python3 -IB constant.py --digits 100',
              'python3 -IB checks/bernstein.py --controls',
              'python3 -IB checks/coercivity.py',
              'python3 -IB checks/gap_inputs.py --controls',
              'python3 -IB checks/translate.py --controls',
              'python3 -IB checks/cluster_split.py --controls'],
    }
    for page, lines in commands.items():
        for cmd in lines:
            need(cmd in text[page-1], 'broken command on page '+str(page)+': '+cmd)


def pages_of(path,count):
    d = pdfium.PdfDocument(path)
    try:
        need(len(d)==count,'page count disagreement')
        short = path.name == 'brief.pdf'
        credit_page = 4 if short else 71
        heading = 'Provenance.' if short else 'Author contributions and use of AI'
        need(count >= credit_page, 'missing contributions page')
        text = []
        for i in range(count):
            p = d[i]
            w,h = p.get_size()
            need(abs(w-595.28)<0.1 and abs(h-841.89)<0.1, 'paper size')
            txt=p.get_textpage()
            foot=txt.get_text_bounded(40,0,w-40,53)
            need(' '.join(foot.split())==str(i+1),'page footer '+str(i+1))
            head=' '.join(txt.get_text_bounded(40,785,w-40,h).split())
            opening=OPENING+(' \u00b7 Short note' if short else '')+' '+MANUSCRIPT_DATE
            running=RUNNING+(' \u00b7 Short note' if short else '')
            need(head==(opening if i==0 else running),'page header '+str(i+1)+' '+repr(head))
            content=txt.get_text_bounded(45,53,w-45,785)
            text.append(content)
            need('??' not in content and '\ufffd' not in content and len(content)>500,
                 'page text '+str(i+1))
            if i==0:
                need(AUTHOR in content and MAIL in content and ORCID.split('/')[-1] in content,
                     'author identification')
            if not short and i + 1 == 4:
                note = ' '.join(content.split())
                need('Erdős Problem a Day.' in note and
                     'Automated review of submission frwc5c, 25 December 2026 (Claude Opus 5.5).' in note,
                     'automated review attribution')
            if i + 1 == credit_page:
                # Check the statement readers see, independently of the file metadata.
                _, label, credit = ' '.join(content.split()).partition(heading)
                need(label, 'missing contributions heading')
                if not short:
                    statement = ('He submitted both earlier versions for assessment and examined '
                                 'the resulting report (Section 1.3).')
                    need(credit.count(statement)==1, 'author statement on earlier submissions')
                for term in (AUTHOR, 'Anthropic Claude', 'OpenAI Codex', 'NOTICE',
                             'directed the research', 'proofs'):
                    need(term in credit, 'missing attribution '+term)
            txt.close()
            p.close()
        if short:
            rows = {r[0]:r[1:] for r in destinations(path.parent)}
            n,pg,_ = rows['thm:translation']
            need((' '.join(text[2].split())).count('Theorem '+n+', p. '+pg)==2,
                 'wrong short note cross-reference')
            need('formal proof' in text[3] and 'determination' in text[3], 'formal proof in note')
        else:
            body=' '.join((' '.join(text)).split())
            for phrase in ('Erdos170.erdos170.integral_limit','Erdos170.erdos170.determination',
                           'The formal proof requires no external numerical hypotheses.',
                           'Nine of its twelve internal joins have downward jumps.',
                           'The identity follows from the algebraic proof above.'):
                need(phrase in body, 'verification scope '+phrase)
        check_commands(text, short)
    finally:
        d.close()


def verify(path):
    short = path.name == 'brief.pdf'
    with path.open('rb') as f:
        doc = PDFDocument(PDFParser(f))
        meta = {k: decode_text(v) for k,v in doc.info[0].items() if isinstance(v,bytes)}
        need(meta.get('Author') == AUTHOR, 'author')
        need(meta.get('Title') == TITLE + ('. Short note' if short else ''), 'title')
        need('3.1.0' not in meta['Subject'], 'package number in paper metadata')
        for s in (OPENING,MANUSCRIPT_DATE,'Independent Researcher, Spain',MAIL,ORCID.split('/')[-1]):
            need(s in meta['Subject'], 'subject missing '+s)
        for s in ('sparse rulers', 'difference bases', 'autocorrelation',
                  'Erdos problem 170', 'computer-assisted proof', 'Lean 4'):
            need(s in meta['Keywords'], 'keyword missing '+s)
        need(meta['CreationDate'].startswith('D:20270101000000'), 'date')
        pages = list(PDFPage.create_pages(doc))
        numbers = {p.pageid:i+1 for i,p in enumerate(pages)}
        need(len(numbers)==len(pages) and len(pages)==(4 if short else 253),'page count')
        seen = {}
        def target(name,where):
            if name in seen:
                return
            try:
                entry=resolve1(doc.get_dest(name))
            except PDFDestinationNotFound as e:
                raise ValueError(f'unresolved {name!r} in {where}') from e
            if isinstance(entry,dict):
                entry=resolve1(entry['D'])
            dest=numbers.get(entry[0].objid)
            need(dest is not None, f'unresolved page in {where}')
            seen[name]=dest
        first = set()
        review_pages = []
        archive_url = 'https://github.com/jrusakie/erdos-170/releases/tag/certificate-v4.0.0'
        notice_url = 'https://github.com/jrusakie/erdos-170/blob/certificate-v4.0.0/NOTICE'
        edition_links = {archive_url: [], notice_url: []}
        internal = external = bookmarks = 0
        for n,page in enumerate(pages,1):
            for ref in (resolve1(page.annots) or ()):
                link=resolve1(ref)
                need(link['Subtype'].name=='Link','annotation')
                x,y,X,Y=map(float,resolve1(link['Rect']))
                need(0<=x<X<=page.mediabox[2] and 0<=y<Y<=page.mediabox[3], f'link outside p. {n}')
                a=resolve1(link['A'])
                if a['S'].name=='GoTo':
                    target(a['D'],f'link on p. {n}')
                    internal+=1
                else:
                    need(a['S'].name=='URI','unexpected action')
                    url=decode_text(a['URI'])
                    need(urlparse(url).scheme in ('https','mailto') and ' ' not in url,'URL '+url)
                    if url in edition_links:
                        edition_links[url].append(n)
                    if url==REVIEW:
                        review_pages.append(n)
                    if n==1:
                        first.add(url)
                    external+=1
        need(review_pages == ([1] if short else [4]), 'review link placement')
        need({ORCID,'mailto:'+MAIL} <= first, 'author links')
        need(edition_links[archive_url] == ([4] if short else [70]), 'versioned archive link')
        need(edition_links[notice_url] == ([4] if short else [71]), 'contribution record link')
        try:
            for _,title,_,action,_ in doc.get_outlines():
                a=resolve1(action)
                need(a['S'].name=='GoTo','external bookmark')
                target(a['D'],'bookmark '+title)
                bookmarks+=1
        except PDFNoOutlines:
            need(short,'missing outline')
        if not short:
            rows = destinations(path.parent)
            for key,number,pg,anchor in rows:
                name=anchor.encode('ascii')
                target(name,key)
                need(seen[name]==int(pg), f'{key} {number} should lead to p. {pg}, found p. {seen[name]}')
            print('ANCHORS OK',len(rows),'labels on their stated pages')
            need(internal>=2200 and bookmarks>=120 and
                 all(x in seen for x in (b'thm.3.1',b'thm.5.3',b'thm.6.2')), 'incomplete links')
        pages_of(path,len(pages))
        print('PDF OK',path.name,len(pages),'pages',internal,'internal links',bookmarks,
              'bookmarks',external,'external links',sha256(path.read_bytes()).hexdigest())


if __name__ == '__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('directory',type=Path,nargs='?',default=Path(__file__).resolve().parent)
    root=args.parse_args().directory
    for name in ('brief.pdf','constant.pdf'):
        verify(root/name)
