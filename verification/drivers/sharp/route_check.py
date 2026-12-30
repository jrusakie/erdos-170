"""Cotejo de la exportación de GOLD contra los objetos y sus objetivos explícitos.

El lector de este archivo no tiene autoridad lógica. La reconstrucción parte
de los objetos de Lean y la comprobación externa usa el flujo de lean4export.
"""
from pathlib import Path
import json,re,sys,hashlib
from collections import Counter
from decimal import Decimal
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import focus_graph as graph
import route_match

OUT=HERE/'route'
SPEC=HERE/'focus_targets.tsv'
S13=graph.PATH+'Section13.paidS13'
NEEDED={graph.Q+'erdos170',graph.Q+'rational_slot',graph.E+'determination',
        graph.E+'restricted_lower',graph.E+'lower_by_rigidity',
        graph.E+'restricted_equality',graph.E+'integral_limit',graph.CALC+'check_complete',
        graph.CALC+'calculate_error',graph.CALC+'data_size',graph.CALC+'search_grid',
        'Ruler170.Contact.minimum','Ruler170.Contact.unique',graph.Q+'contact_slot',
        graph.SHORT+'input',graph.E+'effective_limit',graph.CALC+'guarded_complete',
        graph.CALC+'guarded_sound',graph.CALC+'header_bounds',graph.CALC+'once_eq',
        'Ruler170.Contact.family','Ruler170.Contact.Shape.continuous',
        graph.Q+'series_slot',graph.Q+'witness_slot',graph.SHORT+'expansion_certificate',
        graph.CALC+'search_probes',graph.CALC+'final_stages',
        graph.PATH+'Cover.complete'}
EXPECTED_TYPES={'def':'def','closed':'thm','theorem':'thm'}
need=graph.require

def digest(file):
    h=hashlib.sha256()
    with file.open('rb') as f:
        while b:=f.read(1048576):
            h.update(b)
    return h.hexdigest()

def validate(rows):
    names={}
    for k,n in rows:
        need(k in EXPECTED_TYPES and n and n not in names,('fila objetivo',k,n))
        names[n]=EXPECTED_TYPES[k]
    need(NEEDED<=set(names),('faltan objetivos',sorted(NEEDED-set(names))))
    return names

def roots():
    rows=[line.split('\t') for line in SPEC.read_text().splitlines()]
    text=(HERE/'lean/Ruler170/RouteTypes.lean').read_text()
    fixed=re.findall(r'^-- (closed|theorem|def) (\S+)$',text,re.M)
    need(fixed==[tuple(x) for x in rows],'clases o nombres distintos de la especificación manual')
    need(re.findall(r'^  @(\S+)$',text,re.M)==[n for _,n in rows] and
         len(re.findall(r'^example : ',text,re.M))==len(rows),'cantidad de tipos esperados')
    return validate(rows)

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

def local_tests():
    rows=[line.split('\t') for line in SPEC.read_text().splitlines()]
    names=validate(rows)
    print('OBJETIVOS',len(names),dict(Counter(names.values())))
    negative('ausencia',lambda:validate([r for r in rows if r[1]!=graph.Q+'erdos170']),'faltan objetivos')
    negative('repetición',lambda:validate(rows+rows[:1]),'fila objetivo')
    check_success('Checked 1006 declarations with no errors\n',1006)
    negative('salida vacía',lambda:check_success('',1006),'salida inesperada')
    negative('recuento',lambda:check_success('Checked 1005 declarations with no errors',1006),
             'salida inesperada')
    negative('hipótesis extra',lambda:check_axioms(graph.STANDARD|{'sorryAx'}),'axiomas inesperados')
    negative('consulta al óptimo',lambda:graph.independent_definition(
        graph.CALC+'calculate',{'SparseRulers.Reference.rulerConstant'}),'definición circular')
    negative('selección encubierta',lambda:graph.independent_definition(
        graph.SHORT+'answer',{graph.MODEL+'number'}),'definición circular')
    negative('testigo en el lector',lambda:graph.independent_definition(
        graph.CALC+'guarded',{graph.CALC+'tape'}),'lector depende del proponente')
    negative('lector sin su programa',lambda:graph.independent_definition(
        graph.CALC+'calculate',{graph.CALC+'calculate'}),'propuesta')
    negative('tipo sin prueba',lambda:check_types({graph.Q+'erdos170':'def'}, {graph.Q+'erdos170':'thm'}),
             'tipo de declaración')
    t=graph.report(HERE/'focuscheck_s13b.ndjson',[S13])
    need(t.control is not None and t.control[1]==1006,'corte del piloto')
    print('Control del piloto',t.control)

def check_axioms(actual):
    need(set(actual)==graph.STANDARD,('axiomas inesperados',actual))

def check_types(actual,expected):
    for n,k in expected.items():
        need(actual.get(n)==k,('tipo de declaración',n,k,actual.get(n)))

def logic_inventory(directory):
    expected=roots()
    lean={}
    sources=set()
    for line in (directory/'nodes.tsv').read_text().splitlines():
        n,m,k=line.split('\t')
        n=re.sub(r'«(\d+)»',r'\1',n)
        need(n not in lean,('nombre repetido',n))
        lean[n]=k
        sources.add(m)
    check_types(lean,expected)
    check_axioms(n for n,v in lean.items() if v=='axiom')
    need((directory/'local.txt').read_text().splitlines()==list(expected),'lista de raíces')
    print('Inventario Lean',len(lean),'declaraciones',len(sources),'módulos alcanzados')
    return lean

def sample_match(directory):
    p=HERE/'focuscheck_s13b.ndjson'
    t=graph.report(p,[S13])
    need(t.control is not None and t.control[1]==1006,'piloto')
    route_match.dependencies(t,directory)
    route_match.pairs(p,t,directory,[S13])
    for role,term in [('type','False'),('value','True.intro')]:
        negative(role,lambda:route_match.pairs(p,t,directory,[S13],(S13,role,t.control[2][term])),
                 'expresiones distintas')

def exported(packet,directory):
    expected=roots()
    lean=logic_inventory(directory)
    terms=graph.report(packet,list(expected))
    check_axioms(terms.axioms)
    result={terms.names[i]:k for i,k in terms.kind.items()}
    check_types(result,expected)
    need(set(result)==set(lean),('diferencia de nombres',len(result),len(lean),
        sorted(set(result)-set(lean))[:12],sorted(set(lean)-set(result))[:12]))
    check_types(result,{k:('inductive' if v in ('ind','rec','ctor') else v) for k,v in lean.items()})
    refs=route_match.dependencies(terms,directory)
    matches=route_match.pairs(packet,terms,directory,expected)
    need(terms.control is not None,'sin control de la rama 13')
    offset,count,ids=terms.control
    need(set(ids)=={'True.intro','False'},('literales previos al control',ids))
    certificate={'counts':dict(Counter(result.values())), 'declarations':len(result),
        'scope':digest(HERE/'focus_manifest.json'),'graph':directory.name,
        'classified':SPEC.read_text().splitlines(),
        'terms':matches,'references':refs,
        'tables':{f:digest(directory/f) for f in ('edges.tsv','terms.ndjson','roots.ndjson')},
        'hash':terms.sha256,'spec':digest(SPEC),'packet':packet.name,'roots':list(expected),
        'nodes':digest(directory/'nodes.tsv'),'prefix':[offset,count,ids]}
    with packet.with_suffix('.checked.json').open('x') as out:
        json.dump(certificate,out,indent=2,sort_keys=True)
        out.write('\n')
    print('COINCIDENCIA',len(result),'declaraciones. Control',offset,count,ids)

def evidence(packet):
    data=json.loads(packet.with_suffix('.checked.json').read_text())
    need(data['scope']==digest(HERE/'focus_manifest.json') and
         data['classified']==SPEC.read_text().splitlines(),'manifiesto o clases distintos')
    bound=OUT/data['graph']
    need(data['nodes']==digest(bound/'nodes.tsv') and
         data['tables']=={f:digest(bound/f) for f in ('edges.tsv','terms.ndjson','roots.ndjson')},
         'cambio del inventario de objetos')
    need(data['packet']==packet.name and digest(SPEC)==data['spec'] and
        list(roots())==data['roots'],'datos de otra exportación')
    need(digest(packet)==data['hash'],'cambio del flujo exportado')
    return data

def page_error(part):
    """Un bit de la cota inferior de la zona 1 en la página final de S13."""
    src=(HERE/'lean/Ruler170/FocusRunS13P000.lean').read_text()
    pages=re.findall(r'gramDigits% 12 48 0 "([a-f0-9]+)"',src)
    need(len(pages)==3 and all(len(p)==80*6*12 for p in pages),'formato S13')
    need(src.count('def moves1 : List Move := [')==1 and
         src.split('def moves1 : List Move := [')[1].split('theorem part1')[0].count('⟨.ray 6 ')==1,
         'movimiento final S13')
    before,end=[int(''.join(reversed(re.findall('.{12}',x))),16) for x in pages[1:]]
    need(before % 2**48==end % 2**48==106214689759796 and
         (end >> 1440) % 2**96==1,'zonas de S13')
    # Decimal convierte exactamente al escribir el natural. No se convierte a float.
    literal=b'"natVal":"'+str(Decimal(end)).encode()+b'"'
    need(part.count(literal)==1,'literal de página ausente o repetido')
    pos=part.index(literal)+len(literal)-2
    result=part[:pos]+bytes([part[pos]^1])+part[pos+1:]
    alt=b'"natVal":"'+str(Decimal(end ^ 1)).encode()+b'"'
    need(result.count(alt)==1 and (end ^ 1)==end+1,'alteración aritmética')
    return result

def controls(packet):
    data=evidence(packet)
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

if __name__=='__main__':
    match sys.argv[1:]:
        case ['pilot']: local_tests()
        case ['sample_match',directory]: sample_match(OUT/directory)
        case ['exported',name,directory]: exported(OUT/name,OUT/directory)
        case ['controls',name]: controls(OUT/name)
        case _: raise ValueError('modo incorrecto')
