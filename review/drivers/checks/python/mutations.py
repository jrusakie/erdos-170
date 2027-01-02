from decimal import Decimal
import re,json,hashlib,focus_graph as graph
from pathlib import Path
HERE=Path(__file__).resolve().parent
need=graph.require
def digest(file):
    h=hashlib.sha256()
    with file.open('rb') as f:
        while b:=f.read(1048576):
            h.update(b)
    return h.hexdigest()
def negative(label,f,reason):
    try:
        f()
    except ValueError as exc:
        need(reason in str(exc),('motivo inesperado',label,str(exc)))
        print('RECHAZO ESPERADO',label,reason)
        return
    raise ValueError('control aceptado '+label)

def check_success(s,n):
    need(s.strip()==f'Checked {n} declarations with no errors','salida inesperada de Nanoda')

def check_axioms(actual):
    need(set(actual)==graph.STANDARD,('axiomas inesperados',actual))

def check_types(actual,expected):
    for n,k in expected.items():
        need(actual.get(n)==k,('tipo de declaración',n,k,actual.get(n)))

def page_error(part):
    """Un bit de la cota inferior de la zona 1 en la página final de S13."""
    src=(HERE.parents[1]/'project/Ruler170/FocusRunS13P000.lean').read_text()
    pages=re.findall(r'gramDigits% 12 48 0 "([a-f0-9]+)"',src)
    need(len(pages)==3 and all(len(p)==80*6*12 for p in pages),'formato S13')
    need(src.count('def moves1 : List Move := [')==1 and
         src.split('def moves1 : List Move := [')[1].split('theorem part1')[0].count('⟨.ray 6 ')==1,
         'movimiento final S13')
    before,end=[int(''.join(reversed(re.findall('.{12}',x))),16) for x in pages[1:]]
    need(before % 2**48==end % 2**48==106214689759796 and
         (end >> 1440) % 2**96==1,'zonas de S13')
    # gramDigits% escribe la página como suma de trozos desplazados de 8192 bits. El bit 0 está en el primero.
    first,previous=[x % 2**8192 for x in (end,before)]
    need(end.bit_length()>12288 and first!=previous,'trozos de S13')
    # Decimal convierte exactamente al escribir el natural. No se convierte a float.
    literal=b'"natVal":"'+str(Decimal(first)).encode()+b'"'
    need(part.count(literal)==1,'literal de página ausente o repetido')
    pos=part.index(literal)+len(literal)-2
    result=part[:pos]+bytes([part[pos]^1])+part[pos+1:]
    alt=b'"natVal":"'+str(Decimal(first ^ 1)).encode()+b'"'
    need(result.count(alt)==1 and (end ^ 1)==end+1 and (first ^ 1)==first+1,'alteración aritmética')
    return result

def controls(packet):
    data=json.loads(packet.with_suffix('.checked.json').read_text())
    need(digest(packet)==data['hash'],'packet changed')
    offset,count,ids=data['prefix']
    need(0<offset<64*2**20,('tamaño de control',offset))
    with packet.open('rb') as f:
        prefix=f.read(offset)
        record=f.readline()
    row=json.loads(record)
    need(list(row)==['thm'] and row['thm']['levelParams']==[],'control sin teorema cerrado')
    for key in ('intact','type','value'):
        saved=record
        if key!='intact':
            t=json.loads(record)
            target=ids['False' if key=='type' else 'True.intro']
            need(t['thm'][key]!=target,'mutación vacía')
            t['thm'][key]=target
            saved=json.dumps(t,separators=(',',':')).encode()+b'\n'
        part=packet.with_suffix('.'+key+'.ndjson')
        with part.open('xb') as f:
            f.write(prefix)
            f.write(saved)
        print(part.name,digest(part),count,key)
    alt=packet.with_suffix('.page.ndjson')
    with alt.open('xb') as f:
        f.write(page_error(prefix+record))
    print(alt.name,digest(alt),count,'S13P000.stop zone 1 +1')
