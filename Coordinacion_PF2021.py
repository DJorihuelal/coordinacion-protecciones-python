# -*- coding: utf-8 -*-
"""PowerFactory 2021 SP2 - V7.8, coordinacion del estado operativo actual.
Trabaja sobre la topologia preparada por el especialista. No maniobra interruptores,
no genera escenarios FLISR ni exige que todas las cabeceras originales esten cerradas.
Recupera la seleccion de barras V7.4; conectividad efectiva unica y auditoria de sectores.
Conserva lector de libreria, planilla visual, criterios y busqueda secuencial V7.5.
Resultados analiticos de tesis, no ajustes certificados de campo. Solo copia del proyecto.
No se garantiza optimizacion global ni ajustes comunes a topologias no estudiadas.
V7.8: IEC 60909 en puntos criticos por zona (3F y 1F-T proximas francas,
2F remota 20 ohm y 1F-T remota 400 ohm por defecto). Barrido analitico
entre corrientes de referencia emparejadas; prioridad a dial/retardo.
No certifica todos los nodos ni todos los estados; solo copia de estudio.
"""
import csv
import html
import itertools
import math
import os
import re
import unicodedata
import time
import traceback
import webbrowser
from collections import defaultdict, deque
from datetime import datetime
from pathlib import Path

CURVES = {'IEC SI':(.14,.02,0), 'IEC VI':(13.5,1,0), 'IEC EI':(80,2,0), 'IEC LI':(120,1,0),
          'IEEE MI':(.0515,.02,.114), 'IEEE VI':(19.61,2,.491),
          'IEEE EI':(28.2,2,.1217)}
EPS = 1e-8
class Cancel(Exception): pass
class Limit(Exception): pass

def get(o,a,default=None):
    try:
        v=o.GetAttribute(a)
        return default if v is None else v
    except Exception: return default

def key(o): return o.GetFullName()
def name(o): return str(get(o,'loc_name',key(o)))
def cls(o): return o.GetClassName()
def unique(xs): return {key(o):o for o in xs if o is not None}
def objs(app,c): return app.GetCalcRelevantObjects('*.'+c) or []
def node(o,i,sw=0):
    try: return o.GetNode(i,sw)
    except Exception: return None

def current(o, attr):
    v=get(o,attr)
    if v is None: raise ValueError('Sin resultado '+attr+' en '+key(o))
    unit=str(o.GetAttributeUnit(attr)).strip().lower()
    if unit not in ('a','ka'): raise ValueError('Unidad desconocida '+unit+' en '+key(o)+' '+attr)
    v=abs(float(v))*(1000 if unit=='ka' else 1)
    if not math.isfinite(v): raise ValueError('Corriente no finita: '+key(o))
    return v

def write_csv(folder,filename,header,rows):
    with (folder/filename).open('w',encoding='utf-8-sig',newline='') as f:
        w=csv.writer(f,delimiter=';'); w.writerow(header); w.writerows(rows)

def grid(lo,hi,step):
    if not (0<lo<=hi and step>0): raise ValueError('Rango invalido')
    n=int(math.floor((hi-lo)/step+1e-8))+1
    if n>10000: raise ValueError('Dominio demasiado grande; revise pasos reales')
    return [round(lo+i*step,10) for i in range(n)]

def stage_trip(a,i):
    ip,td,curve,direction=a
    if direction and i*direction<=0: return math.inf
    i=abs(i)
    if i<=ip: return math.inf
    m=i/ip
    if m<getattr(curve,'imin',1.):return math.inf
    m=min(m,getattr(curve,'imax',math.inf))
    if curve=='DT':t=td
    else:
        k,p,b=CURVES[curve]
        t=td*(k/math.expm1(p*math.log(m))+b)
    return min(getattr(curve,'tmax',math.inf),max(getattr(curve,'tmin',0.),t*getattr(curve,'factor',1.)+getattr(curve,'adder',0.)))

def trip(setting,i):
    return min((stage_trip(a,i) for a in setting),default=math.inf)

class UI:
    def __init__(self):
        import tkinter as tk
        from tkinter import simpledialog, messagebox, filedialog
        self.tk=tk; self.sd=simpledialog; self.mb=messagebox; self.fd=filedialog
        self.root=tk.Tk(); self.root.withdraw()
    def ask(self,title,prompt,initial=''):
        x=self.sd.askstring(title,prompt,initialvalue=str(initial),parent=self.root)
        if x is None: raise Cancel()
        return x.strip()
    def num(self,title,prompt,initial=None,integer=False):
        f=self.sd.askinteger if integer else self.sd.askfloat
        x=f(title,prompt,initialvalue=initial,parent=self.root)
        if x is None: raise Cancel()
        if not math.isfinite(x): raise ValueError('Numero no finito')
        return x
    def yes(self,title,msg,default="yes"): return self.mb.askyesno(title,msg,parent=self.root,default=default)
    def info(self,title,msg): self.mb.showinfo(title,msg,parent=self.root)
    def choose(self,title,labels,minimum=1,maximum=None,selected=(),facets=None):
        tk=self.tk; win=tk.Toplevel(self.root); win.title(title); win.geometry('1050x570'); win.attributes('-topmost',True)
        tk.Label(win,text=title,wraplength=1000,justify='left').pack(anchor='w',padx=8,pady=5)
        bar=tk.Frame(win);bar.pack(fill='x',padx=8)
        tk.Label(bar,text='Buscar por nombre o codigo:').pack(side='left')
        query=tk.StringVar(); entry=tk.Entry(bar,textvariable=query);entry.pack(side='left',fill='x',expand=True,padx=8)
        tk.Button(bar,text='Limpiar',command=lambda:query.set('')).pack(side='right')
        facet=tk.StringVar(value='Todas')
        if facets is not None:
            from tkinter import ttk
            filt=tk.Frame(win);filt.pack(fill='x',padx=8,pady=4)
            tk.Label(filt,text='Tension nominal:').pack(side='left')
            ttk.Combobox(filt,textvariable=facet,values=['Todas']+sorted(set(facets)),state='readonly',width=22).pack(side='left',padx=8)
        count=tk.StringVar();tk.Label(win,textvariable=count).pack(anchor='w',padx=8)
        frame=tk.Frame(win); frame.pack(fill='both',expand=True,padx=8)
        lb=tk.Listbox(frame,selectmode='extended' if maximum!=1 else 'browse',exportselection=False,font=('Consolas',10));lb.pack(side='left',fill='both',expand=True)
        sy=tk.Scrollbar(frame,command=lb.yview);sy.pack(side='right',fill='y');lb.config(yscrollcommand=sy.set)
        sx=tk.Scrollbar(win,orient='horizontal',command=lb.xview);sx.pack(fill='x');lb.config(xscrollcommand=sx.set)
        chosen=set(selected); visible=[]; updating=[False]
        def sync(event=None):
            if updating[0]:return
            old=chosen-set(visible); cur={visible[i] for i in lb.curselection()}
            if maximum==1 and cur:old=set()
            chosen.clear();chosen.update(old|cur)
            count.set('%d seleccionados | %d visibles | Ctrl/Shift para seleccion multiple'%(len(chosen),len(visible)))
        def refresh(*args):
            updating[0]=True
            q=query.get().strip().casefold();visible[:]=[i for i,l in enumerate(labels) if all(w in l.casefold() for w in q.split()) and (facets is None or facet.get()=='Todas' or facets[i]==facet.get())]
            lb.delete(0,'end')
            for j,i in enumerate(visible):
                lb.insert('end',labels[i])
                if i in chosen:lb.selection_set(j)
            updating[0]=False
            count.set('%d seleccionados | %d visibles | Ctrl/Shift para seleccion multiple'%(len(chosen),len(visible)))
        lb.bind('<<ListboxSelect>>',sync);query.trace_add('write',refresh);facet.trace_add('write',refresh);refresh()
        result=[];accepted=[False]
        def ok():
            sync();sel=sorted(chosen)
            if len(sel)<minimum or (maximum is not None and len(sel)>maximum):
                self.mb.showwarning('Seleccion','Seleccione la cantidad solicitada.',parent=win);return
            result.extend(sel);accepted[0]=True;win.destroy()
        def clear():
            chosen.clear();refresh()
        tk.Button(win,text='Aceptar',command=ok).pack(side='right',padx=8,pady=8)
        tk.Button(win,text='Cancelar',command=win.destroy).pack(side='right',pady=8)
        tk.Button(win,text='Quitar seleccion',command=clear).pack(side='left',padx=8)
        win.protocol('WM_DELETE_WINDOW',win.destroy);win.grab_set();entry.focus_set();self.root.wait_window(win)
        if not accepted[0]:raise Cancel()
        return result
    def pick(self,title,items,minimum=1,maximum=None,selected=()):
        return [items[i] for i in self.choose(title,[name(o)+' | '+key(o) for o in items],minimum,maximum,selected)]

# V4: seleccion global de barras por iUsage=0, sin codigos ni nombres fijos.
# La asociacion usa identidad de objetos, cubiculos y conexiones cerradas.

def object_class(o,c):
    try:return o is not None and cls(o)==c
    except Exception:return False

def ancestor(o,classes):
    for _ in range(16):
        if o is None:return None
        if cls(o) in classes:return o
        try:o=o.GetParent()
        except Exception:return None
    return None

def station(o):
    return ancestor(o,('ElmSubstat','ElmTrfstat'))

def endpoints(o,active=False):
    if active:
        a,b=closed_terminal(o,0),closed_terminal(o,1)
    else:
        a,b=node(o,0,0),node(o,1,0)
    if not object_class(a,'ElmTerm') or not object_class(b,'ElmTerm') or key(a)==key(b):return None
    return a,b


def feeder_origin(f):
    c=get(f,'obj_id')
    if not object_class(c,'StaCubic'):
        try:c=f.GetParent()
        except Exception:c=None
    if not object_class(c,'StaCubic'):return None
    t=ancestor(c,('ElmTerm',));br=get(c,'obj_id')
    if br is None:
        try:br=c.GetBranch()
        except Exception:return None
    if t is None or br is None:return None
    try:
        ep=endpoints(br,False)
        if ep and key(t) in set(map(key,ep)):
            # Confirmar que el cubiculo pertenece al extremo de la rama.
            for i,x in enumerate(endpoints(br) or ()):
                cb=br.GetCubicle(i)
                if key(x)==key(t) and cb is not None and key(cb)==key(c):return t,br
    except Exception:pass
    return None

def upstream_paths(origin,edges,blocked):
    """Solo aristas de maniobra cerradas. Ninguna cabecera de otro feeder.
    Rechaza ciclos en la componente explorada (no elige una ruta arbitraria)."""
    adj=defaultdict(list);terms={key(origin):origin}
    for k,o in edges.items():
        if k in blocked:continue
        ep=endpoints(o,True)
        if not ep:continue
        a,b=ep;ka,kb=key(a),key(b);terms[ka]=a;terms[kb]=b
        adj[ka].append((kb,k));adj[kb].append((ka,k))
    r=key(origin);paths={r:()};parents={r:None};q=deque([r]);cycles=False
    while q:
        u=q.popleft()
        for v,e in sorted(adj[u]):
            if parents[u]==e:continue
            if v in paths:cycles=True;continue
            paths[v]=paths[u]+(e,);parents[v]=e;q.append(v)
    if cycles:raise ValueError('Lazo en conexiones aguas arriba de '+name(origin)+'; revise estado de subestacion.')
    return terms,paths

def voltage_label(o):
    v=get(o,'uknom')
    try:return '%g kV'%float(v)
    except (TypeError,ValueError):return 'kV desconocido'

def same_station(a,b):
    sa,sb=station(a),station(b)
    return sa is not None and sb is not None and key(sa)==key(sb)

def bar_label(o):
    st=station(o);net=ancestor(o,('ElmNet',))
    return '%s | %s | SE: %s | Red: %s | %s | %s'%(name(o),voltage_label(o),name(st) if st else '-',name(net) if net else '-', 'FUERA SERVICIO' if get(o,'outserv',0) else 'EN SERVICIO',key(o))

def contents(o, pattern):
    return o.GetContents(pattern, 1) or []


def state(o):
    v = get(o, 'outserv')
    return 'EN_SERVICIO' if v == 0 else 'FUERA_SERVICIO' if v == 1 else 'NO_VERIFICADO'


def cubicle(o, i):
    try: return o.GetCubicle(i)
    except Exception: return None


def collect_network(app, selected):
    buses, branches, members = {}, {}, {}
    for f in selected:
        bs, br = f.GetBuses(1) or [], f.GetBranches(1) or []
        members[key(f)] = unique(br)
        buses.update(unique(bs)); branches.update(unique(br))
    # GetBranches(1) also returns loads in some PF2021 models.
    # ElmLod is a one-port consumer: keep it in feeder membership and in
    # the electrical model (ComLdf/ComShc), never as an edge of the graph.
    # Do not silently discard any unknown class or multi-terminal device.
    branches = {k:o for k,o in branches.items() if cls(o) != 'ElmLod'}
    unsupported = [o for o in branches.values() if not endpoints(o)]
    branches = {k:o for k,o in branches.items() if endpoints(o)}
    for o in branches.values(): buses.update(unique(endpoints(o)))
    # Include links between members, including normally-open switches.
    for c in ('ElmLne','ElmCoup','RelFuse'):
        for o in objs(app,c):
            ep = endpoints(o)
            if ep and all(key(x) in buses for x in ep): branches[key(o)] = o
    return buses, branches, members, unsupported


def source_candidates(app, selected, members):
    """Criterio de barras V7.4, con origen fisico aunque la salida este abierta.
    Las conexiones efectivas se consultan igual que en routes()."""
    all_feeders=unique(list(objs(app,'ElmFeeder'))+list(selected))
    origins={k:feeder_origin(f) for k,f in all_feeders.items()}
    if any(origins[key(f)] is None for f in selected):
        raise ValueError('No se pudo verificar cubiculo de origen: '+', '.join(name(f) for f in selected if origins[key(f)] is None))
    blocked={key(v[1]) for v in origins.values() if v is not None}
    member_ids=set().union(*(set(x) for x in members.values()))
    couplers={}
    for o in objs(app,'ElmCoup')+objs(app,'RelFuse'):
        ep=endpoints(o,True)
        if ep and key(o) not in blocked and (key(o) not in member_ids or same_station(*ep)):
            couplers[key(o)]=o
    supplies=set()
    for tr in objs(app,'ElmTr2')+objs(app,'ElmTr3'):
        if get(tr,'outserv')!=0:continue
        live=[closed_terminal(tr,i) for i in transformer_sides(tr)]
        for t in live:
            v=terminal_voltage(t) if t is not None else None
            if v is not None and any(h is not None and terminal_voltage(h) is not None and terminal_voltage(h)>v+1e-3 and energized(h) for h in live):supplies.add(key(t))
    for o in objs(app,'ElmXnet'):
        t=closed_terminal(o,0)
        if t is not None and energized(t):supplies.add(key(t))
    result={};audit=[]
    for f in selected:
        fk=key(f);t,br=origins[fk];result[fk]=[]
        if not endpoints(br,True):
            audit.append((name(f),'CABECERA ABIERTA / SIN CONEXION',name(t),name(br)));continue
        terms,paths=upstream_paths(t,couplers,blocked)
        if not set(paths)&supplies:
            audit.append((name(f),'SIN APORTE SUPERIOR CONECTADO',name(t),name(br)));continue
        opts=[]
        for k,path in paths.items():
            o=terms[k];v=terminal_voltage(o);w=terminal_voltage(t)
            if get(o,'iUsage')!=0 or get(o,'outserv',0) or v is None or w is None or abs(v-w)>1e-3:continue
            if not energized(o):continue
            opts.append((o,t,br,tuple(reversed(path))))
        # El orden y las opciones reproducen la V7.4; no se fuerza la barra de mayor tension.
        opts.sort(key=lambda x:(not same_station(x[0],t),len(x[3]),key(x[0])))
        if not opts:raise ValueError('Sin barra verificable aguas arriba de '+name(f))
        result[fk]=opts
        audit.append((name(f),'APORTE ACTIVO',name(t),name(br)))
    return result,couplers,origins,all_feeders,audit


def resolve_sources(app,ui,selected,members,buses,branches,folder,say):
    candidates,couplers,origins,all_feeders,audit=source_candidates(app,selected,members)
    selected_ids={key(f) for f in selected}
    all_heads={key(v[1]) for v in origins.values() if v is not None}
    selected_heads={key(origins[k][1]) for k in selected_ids}
    write_csv(folder,'01_estado_cabeceras.csv',['Alimentador','Estado','Origen fisico','Rama'],audit)
    write_csv(folder,'01_candidatas.csv',['Alimentador','Barra','ID barra','Conexiones hasta origen'],[(name(f),name(o),key(o),len(p)) for f in selected for o,t,br,p in candidates[key(f)]])
    if not any(candidates.values()):raise ValueError('Sin fuentes activas seleccionadas. Revise 01_estado_cabeceras.csv.')
    while True:
        chosen={};roots={};heads={};rows=[]
        trial={e:o for e,o in branches.items() if e not in all_heads or e in selected_heads}
        for f in selected:
            fk=key(f);t,br=origins[fk];trial[key(br)]=br
            opts=candidates[fk]
            if not opts:continue
            existing=[x for x in opts if key(x[0]) in roots]
            if existing:opts=existing
            labels=['%s | %s | %d conexiones'%(name(o),voltage_label(o),len(p)) for o,t,br,p in opts]
            j=0 if len(opts)==1 else ui.choose(name(f)+' - barras conectadas aguas arriba',labels,1,1,selected=(0,))[0]
            o,t,br,path=opts[j];chosen[fk]=opts[j];roots[key(o)]=o;heads[fk]=set(path)|{key(br)}
            for e in path:trial[e]=couplers[e]
            rows.append((name(f),name(o),voltage_label(o),name(t),name(br),key(o),key(t),key(br),' | '.join(path)))
        # Primero el grafo estable de los feeders (V7.4). Solo extender a partir
        # de una trayectoria REAL desde una cabecera activa, nunca desde una isla.
        pathmap=routes(trial,list(roots))
        def check_origins(pp):
            for fk,(o,t,br,path) in chosen.items():
                ep=endpoints(br,True)
                if not ep:raise ValueError('Cabecera cambio de estado: '+name(all_feeders[fk]))
                z=next((key(x) for x in ep if key(x)!=key(t)),None)
                if z is None or pp.get(key(t))!=path or pp.get(z)!=path+(key(br),):raise ValueError('Ruta de origen no coincide: '+name(all_feeders[fk]))
        check_origins(pathmap)
        # Expansión conservadora: solo aristas efectivamente cerradas desde el
        # lado de distribución; se excluyen cabeceras ajenas y la red de SE.
        # No se trata la semilla de una cabecera abierta como una fuente.
        starts={key(v[2]) for v in chosen.values()}
        downstream={z for z,es in pathmap.items() if starts.intersection(es)}
        pool={};physical_inc=defaultdict(list);terms=dict(buses)
        for o in unique(list(trial.values())+sum((objs(app,c) for c in ('ElmLne','ElmCoup','RelFuse')),[])).values():
            e=key(o);ep=endpoints(o);live=endpoints(o,True)
            if ep:
                terms.update(unique(ep))
                for i,t in enumerate(ep):physical_inc[key(t)].append((e,name(o),cls(o),name(ep[1-i]),'CERRADA' if live else 'ABIERTA / NO CONECTADA'))
            if not live or e in all_heads or e in trial or same_station(*live):continue
            a,b=live;v,w=terminal_voltage(a),terminal_voltage(b)
            if v is None or w is None or abs(v-w)>1e-3:continue
            pool[e]=(o,a,b)
        # Usar todas las aristas efectivas del grafo base al recorrer. Así una
        # conexión omitida puede reincorporar una componente de feeder aislada.
        adj=defaultdict(list); head_paths=set().union(*heads.values())
        for e,o in trial.items():
            ep=endpoints(o,True)
            if ep and e not in all_heads and e not in head_paths:
                a,b=map(key,ep);adj[a].append((b,e));adj[b].append((a,e))
        for e,(o,a,b) in pool.items():adj[key(a)].append((key(b),e));adj[key(b)].append((key(a),e))
        upstream=set(pathmap)-downstream
        q=deque(sorted(downstream));seen=set(downstream);added=[]
        while q:
            u=q.popleft()
            for v,e in adj[u]:
                if v in upstream and e not in trial:
                    raise ValueError('Conexion de distribucion hacia otra frontera de SE: '+name(pool[e][0]))
                if e not in trial:
                    trial[e]=pool[e][0];added.append((e,name(trial[e]),u,v))
                if v not in seen and v not in upstream:seen.add(v);q.append(v)
        pathmap=routes(trial,list(roots));check_origins(pathmap)
        write_csv(folder,'01_ramas_incorporadas.csv',['ID','Rama','Terminal desde','Terminal hacia'],added)
        # Verificar cabeceras ajenas por el extremo de distribucion, no por su
        # barra de SE (varias salidas legitimas comparten una misma barra).
        for fk,hit in origins.items():
            if fk in selected_ids or hit is None:continue
            t,br=hit;ep=endpoints(br,True)
            if ep and any(key(x) in pathmap and key(x)!=key(t) for x in ep):
                raise ValueError('Conexion a cabecera ajena al estudio: '+name(all_feeders[fk])+'. Incluya ese alimentador.')
        # Auditar SOLO territorio de feeders seleccionados (no terminales
        # alcanzados por una exploracion sin fuente). Excluir el lado de SE de
        # cada cabecera: puede quedar energizado aunque la salida este abierta.
        relevant={};upstream_terms=set()
        for f in selected:
            fk=key(f);t,br=origins[fk];upstream_terms.add(key(t))
            for o in members[fk].values():
                ep=endpoints(o)
                if ep and not same_station(*ep):relevant.update(unique(ep))
                elif cls(o)=='ElmLod':
                    n=node(o,0,0)
                    if object_class(n,'ElmTerm'):relevant[key(n)]=n
            ep=endpoints(br)
            if ep:relevant.update(unique(x for x in ep if key(x)!=key(t)))
        for k in list(relevant):
            if k in upstream_terms:relevant.pop(k)
        bad=[];details=[]
        for k,t in sorted(relevant.items()):
            if k in pathmap:continue
            live=energized(t)
            if live:bad.append(name(t))
            for e,lab,c,other,st in physical_inc.get(k,[('','','','','SIN RAMAS INVENTARIADAS')]):
                details.append((name(t),k,'ENERGIZADO' if live else 'SIN TENSION DETECTADA',lab,e,c,other,st))
        write_csv(folder,'01_sectores_sin_ruta.csv',['Terminal','ID terminal','Estado flujo','Rama','ID rama','Clase','Otro extremo','Conexion'],details)
        if bad:raise ValueError('%d terminales energizados del area sin ruta a fuente: %s. Revise 01_sectores_sin_ruta.csv.'%(len(bad),', '.join(bad[:4])))
        msg='\n'.join('%s | %s (%s) -> %s -> %s'%r[:5] for r in rows)
        inactive=[r[0] for r in audit if r[1]!='APORTE ACTIVO']
        if inactive:msg+='\nSin aporte por cabecera propia: '+', '.join(inactive)+' (se consideran sus sectores con alimentacion alternativa).'
        if not ui.yes('Validacion 2 - barras y alimentadores',msg+'\n\nConfirme las barras y el estado actual.'):
            if not any(len(x)>1 for x in candidates.values()):raise Cancel()
            continue
        write_csv(folder,'01_fuentes.csv',['Alimentador','Barra','Tension','Origen','Rama cabecera','ID barra','ID origen','ID rama','Ruta aguas arriba'],rows)
        branches.clear();branches.update(trial);buses.update(roots)
        for o in trial.values():buses.update(unique(endpoints(o) or []))
        say('[2] Fuentes confirmadas: '+msg.replace('\n',' | '))
        return chosen,roots,heads,pathmap


def energized(t):
    # m:u belongs to the converged load flow. An unknown value is not evidence
    # of a source. IsEnergized, when available, is an additional positive check.
    try:
        v=float(get(t,'m:u'));return math.isfinite(v) and v>0.05
    except (TypeError,ValueError):
        try:return t.IsEnergized()==1
        except Exception:return False


def closed_terminal(o,i):
    """Effective connection: GetNode(...,1) and explicit cubicle switches."""
    if get(o,'outserv') not in (None,0):return None
    if cls(o) in ('ElmCoup','RelFuse') and get(o,'on_off')==0:return None
    c=cubicle(o,i)
    if c is not None:
        for sw in contents(c,'*.StaSwitch'):
            if get(sw,'on_off')!=1 or get(sw,'outserv')==1:return None
    t=node(o,i,1)
    if not object_class(t,'ElmTerm') or get(t,'outserv')==1:return None
    return t


def terminal_voltage(t):
    try:return float(get(t,'uknom'))
    except (ValueError,TypeError):return None


def transformer_sides(tr):
    """Use actual cubicle references to resolve winding result suffixes."""
    labels=('bushv','buslv') if cls(tr)=='ElmTr2' else ('bushv','busmv','buslv')
    result={}
    for i,default in enumerate(labels):
        c=cubicle(tr,i); matched=[]
        if c is not None:
            matched=[a for a in labels if object_class(get(tr,a),'StaCubic') and key(get(tr,a))==key(c)]
        result[i]=matched[0] if len(matched)==1 else default
    return result


def discover_upper(app, rootmap, members, downstream_used):
    """Scan closed cubicles of the selected MT bus sections. No HV bus sweep.
    A candidate is a physical branch/side/cubicle; transformer windings with
    several closed higher-voltage connections are allowed, not duplicated.
    Other local branches are candidates only after human source validation.
    """
    feeder_edges=set().union(*(set(x) for x in members.values()))
    origins=set()
    for f in objs(app,'ElmFeeder'):
        hit=feeder_origin(f)
        if hit:origins.add(key(hit[1]))
    blocked=set(downstream_used)
    # Do not traverse outgoing feeders or remote distribution lines.
    station_edges={}
    all_local=unique(sum((objs(app,c) for c in ('ElmCoup','ElmLne','RelFuse','ElmTr2','ElmTr3')),[]))
    for e,o in all_local.items():
        if e in blocked or e in origins or cls(o) not in ('ElmCoup','ElmLne','RelFuse'):continue
        a,b=closed_terminal(o,0),closed_terminal(o,1)
        if a is None or b is None:continue
        v,w=terminal_voltage(a),terminal_voltage(b)
        if v is None or w is None or abs(v-w)>1e-3:continue
        if not same_station(a,b):continue
        if e in feeder_edges and not same_station(a,b):continue
        station_edges[e]=o
    result={}; audit=[]; all_edges={}; allowed_sides=defaultdict(set)
    for rid,root in sorted(rootmap.items()):
        v=terminal_voltage(root)
        if v is None:raise ValueError('Tension de barra no verificable: '+name(root))
        adj=defaultdict(list)
        for e,o in station_edges.items():
            a,b=closed_terminal(o,0),closed_terminal(o,1)
            if a is None or b is None or terminal_voltage(a) is None or abs(terminal_voltage(a)-v)>1e-3:continue
            adj[key(a)].append((key(b),e));adj[key(b)].append((key(a),e))
        paths={rid:()};parent={rid:None};q=deque([rid]);cyclic=False
        while q:
            u=q.popleft()
            for z,e in sorted(adj[u]):
                if parent[u]==e:continue
                if z in paths:cyclic=True;continue
                paths[z]=paths[u]+(e,);parent[z]=e;q.append(z)
        # A closed station loop is not silently interpreted as a unique path.
        if cyclic:raise ValueError('Lazo cerrado de barras en '+name(root)+'; revise acoplamientos.')
        candidates={}
        for e,o in sorted(all_local.items()):
            if e in blocked:continue
            is_tr=cls(o) in ('ElmTr2','ElmTr3')
            sides=transformer_sides(o) if is_tr else {0:'bus1',1:'bus2'}
            for i,suffix in sides.items():
                t=node(o,i,0)
                if not object_class(t,'ElmTerm') or key(t) not in paths:continue
                if terminal_voltage(t) is None or abs(terminal_voltage(t)-v)>1e-3:continue
                c=cubicle(o,i)
                reason=''; kind=''; sign=0; hv=()
                if get(o,'outserv') not in (0,None) or (is_tr and get(o,'outserv')!=0):reason='FUERA_SERVICIO_O_NO_VERIFICADO'
                elif c is None or closed_terminal(o,i) is None:reason='CUBICULO_ABIERTO_O_NO_VERIFICADO'
                elif is_tr:
                    high=[j for j in sides if j!=i and terminal_voltage(node(o,j,0)) is not None and terminal_voltage(node(o,j,0))>v+1e-3]
                    live=[]
                    for j in high:
                        h=closed_terminal(o,j)
                        if h is None:continue
                        u=get(h,'m:u')
                        try:
                            if u is not None and float(u)<=0.05:continue
                        except (ValueError,TypeError):pass
                        live.append(j)
                    hv=tuple(live)
                    if not hv:reason='SIN_LADO_SUPERIOR_CERRADO_ENERGIZADO'
                    else:
                        signs={1 if j<i else -1 for j in hv}
                        if len(signs)!=1:reason='SENTIDO_SUPERIOR_AMBIGUO'
                        else:kind='TRANSFORMADOR_CONECTADO';sign=next(iter(signs))
                else:
                    other=closed_terminal(o,1-i)
                    if other is None:reason='EXTREMO_OPUESTO_ABIERTO'
                    elif key(other) in paths:
                        # On station couplers, direction is from the farther
                        # section to the root. Include both measuring sides.
                        d0,d1=len(paths[key(t)]),len(paths[key(other)])
                        if d0==d1:reason='SENTIDO_DE_ACOPLE_AMBIGUO'
                        else:
                            toward=i if d0<d1 else 1-i
                            sign=1 if toward==1 else -1
                            kind='ACOPLE_INTERNO_VALIDAR_APORTE'
                    else:
                        sign=1 if i==1 else -1
                        kind='OTRO_FEEDER_VALIDAR_APORTE' if e in origins else 'RAMA_CONECTADA_VALIDAR_APORTE'
                if not reason:
                    pos=(e,i,key(c)); candidates[pos]=(sign,kind,tuple(paths[key(t)]),hv)
                    all_edges[e]=o;allowed_sides[e].add(i);reason=kind
                audit.append((rid,name(root),e,name(o),suffix,reason,key(t),key(c) if c else '',str(hv)))
        result[rid]=candidates
    return result,all_edges,dict(allowed_sides),audit


def upper_slot(pos):
    # Distinct route key for each measurement cubicle, including two windings
    # of the same transformer. Actual current always read from its own side.
    return 'SUPERIOR|'+pos[2]


def upper_paths(branches,edges,z,prefixes):
    r=path_origin(branches,edges,z)
    base=signed_path(branches,edges,z)
    for slot,sign in prefixes[r]:
        signs=dict(base);signs[slot]=sign
        yield (slot,)+edges,signs


def choose_upper(ui,rootmap,selected,chosen,candidates,active,all_branches):
    selected_by_root={};rows=[];view=[]
    for r,root in sorted(rootmap.items()):
        fs=', '.join(name(f) for f in selected if key(chosen[key(f)][0])==r)
        opts=sorted((p for p in candidates[r] if p in active),key=lambda p:(candidates[r][p][1]!='TRANSFORMADOR_CONECTADO',route_label(active[p]),p))
        if not opts:raise ValueError('Sin rele superior activo candidato en '+name(root)+'; revise 01_transformadores_superiores.csv y 02_alertas_reles.csv.')
        labels=[]
        for p in opts:
            sign,kind,path,hv=candidates[r][p];br=all_branches[p[0]]
            side=transformer_sides(br)[p[1]] if cls(br) in ('ElmTr2','ElmTr3') else 'bus%d'%(p[1]+1)
            labels.append('%s | %s | %s | %s | %s'%(route_label(active[p]),name(br),side,kind,p[2]))
        auto=[i for i,p in enumerate(opts) if candidates[r][p][1]=='TRANSFORMADOR_CONECTADO']
        # No automatic assignment when there are several candidates.
        idx=ui.choose('Validacion 3B - '+name(root)+' / '+fs+' - elija UNO o VARIOS reles superiores (Ctrl/Shift)',labels,1,selected=tuple(auto) if len(auto)==1 else ())
        ps=tuple(opts[i] for i in idx);selected_by_root[r]=ps
        view.append(name(root)+' | '+fs)
        for p in opts:
            sign,kind,path,hv=candidates[r][p];o=active[p][0][0]
            rows.append((fs,name(root),name(o),key(o),p[0],p[1],p[2],kind,sign,'SI' if p in ps else 'NO'))
            if p in ps:view.append('  '+name(o)+' ['+kind+']')
        if any(candidates[r][p][1]!='TRANSFORMADOR_CONECTADO' for p in ps):
            if not ui.yes('Validar aporte superior manual','Confirme que los reles elegidos de ramas/acoples son realmente respaldos aguas arriba y que su sentido de corriente hacia la barra es correcto. Una salida de otro feeder conectada a la barra NO es necesariamente una fuente. ¿Confirmar?',default='no'):raise Cancel()
        omitted=[p for p in opts if candidates[r][p][1]=='TRANSFORMADOR_CONECTADO' and p not in ps]
        if omitted and not ui.yes('Aportes no seleccionados','Hay otros reles de transformadores conectados no seleccionados:\n'+'\n'.join(route_label(active[p]) for p in omitted)+'\nConfirme que los respaldos seleccionados cubren los aportes pertinentes. El reporte solo verificara los reles elegidos.',default='no'):raise Cancel()
    if not show_text(ui,'Confirmar protecciones superiores seleccionadas','\n'.join(view)+'\n\nCada rele seleccionado sera una cadena de respaldo independiente. No se conectaran entre si como si estuvieran en serie.'):raise Cancel()
    return selected_by_root,rows


def path_origin(branches,edges,z):
    for e in reversed(edges):
        a,b=endpoints(branches[e],True);a,b=key(a),key(b)
        if z==a:z=b
        elif z==b:z=a
        else:raise ValueError('Ruta discontinua '+e)
    return z


def pick_locks(ui,mapped,upper_ids):
    """One selection, zero allowed, upstream recommended but editable."""
    items=sorted(unique(o for o,br,side,blocks in mapped).values(),key=lambda o:(key(o) not in upper_ids,name(o),key(o)))
    tk=ui.tk; win=tk.Toplevel(ui.root);win.title('Frontera operativa bloqueada');win.geometry('850x570');win.attributes('-topmost',True)
    tk.Label(win,text='Seleccione los reles/reconectadores cuyos ajustes NO deben cambiar. Puede dejar todos sin marcar. Los superiores se sugieren marcados.',wraplength=810,justify='left').pack(anchor='w',padx=12,pady=10)
    frame=tk.Frame(win);frame.pack(fill='both',expand=True,padx=12)
    canvas=tk.Canvas(frame,highlightthickness=0);canvas.pack(side='left',fill='both',expand=True)
    sy=tk.Scrollbar(frame,command=canvas.yview);sy.pack(side='right',fill='y');canvas.configure(yscrollcommand=sy.set)
    content=tk.Frame(canvas);window=canvas.create_window((0,0),window=content,anchor='nw')
    content.bind('<Configure>',lambda e:canvas.configure(scrollregion=canvas.bbox('all')))
    canvas.bind('<Configure>',lambda e:canvas.itemconfigure(window,width=e.width))
    count=tk.StringVar(); vals=[tk.BooleanVar(value=key(o) in upper_ids) for o in items]
    def update(*args):count.set('%d bloqueados / %d reles activos'%(sum(v.get() for v in vals),len(vals)))
    for o,v in zip(items,vals):
        label=name(o)+('  [AGUAS ARRIBA - recomendado]' if key(o) in upper_ids else '')
        tk.Checkbutton(content,text=label,variable=v,anchor='w',justify='left',command=update).pack(fill='x',anchor='w',pady=2)
    tk.Label(win,textvariable=count).pack(anchor='w',padx=12,pady=6);update()
    def set_all(value):
        for v in vals:v.set(value)
        update()
    result=[];accepted=[False]
    def ok():
        result.extend(key(o) for o,v in zip(items,vals) if v.get());accepted[0]=True;win.destroy()
    tk.Button(win,text='Confirmar seleccion',command=ok).pack(side='right',padx=10,pady=10)
    tk.Button(win,text='Cancelar',command=win.destroy).pack(side='right',pady=10)
    tk.Button(win,text='Desmarcar todos',command=lambda:set_all(False)).pack(side='left',padx=10,pady=10)
    tk.Button(win,text='Marcar todos',command=lambda:set_all(True)).pack(side='left',pady=10)
    win.protocol('WM_DELETE_WINDOW',win.destroy);win.grab_set();ui.root.wait_window(win)
    if not accepted[0]:raise Cancel()
    return set(result)


def inventory(app,branches,allowed_sides=None):
    """All instances per cubicle, not one relay per node or name."""
    found={}; fuses={}; errors=[]
    for c in ('ElmRelay',):
        for o in objs(app,c): found[key(o)]=o
    # Recursive cubicle scan also finds out-of-service copies not in global scan.
    cube_index={}
    for e,br in sorted(branches.items()):
        for i in (allowed_sides.get(e,range(3 if cls(br)=='ElmTr3' else 2)) if allowed_sides is not None else range(3 if cls(br)=='ElmTr3' else 2)):
            c=cubicle(br,i)
            if c is None: continue
            cube_index[key(c)]=(e,i,c)
            for typ in ('ElmRelay',):
                try: found.update(unique(contents(c,'*.'+typ)))
                except Exception as ex: errors.append((key(c),typ,str(ex)))
    positions=defaultdict(list)
    for k,o in sorted(found.items()):
        c=ancestor(o,('StaCubic',))
        if cls(o)!='ElmRelay' and k in branches:
            fuses[k]=o;continue
        if c is None or key(c) not in cube_index: continue
        e,i,c=cube_index[key(c)]
        if cls(o)!='ElmRelay': fuses[k]=o
        blocks=[]
        if cls(o)=='ElmRelay':
            for typ in ('RelToc','RelIoc'):
                try: blocks.extend(contents(o,'*.'+typ))
                except Exception as ex: errors.append((k,typ,str(ex)))
            for x in get(o,'pdiselm',[]) or []:
                if x is not None and cls(x) in ('RelToc','RelIoc'): blocks.append(x)
        blocks=sorted(unique(blocks).values(),key=key)
        positions[(e,i,key(c))].append((o,blocks))
        if not blocks: errors.append((k,'ElmRelay','Sin bloques RelToc/RelIoc; no incluido como sobrecorriente'))
    # Only positions with overcurrent models are in scope. At such a cubicle,
    # count ALL ElmRelay instances, including a copy with no readable blocks.
    positions=defaultdict(list,{p:es for p,es in positions.items() if any(bs for o,bs in es)})
    # A fuse that is itself a branch is represented once as a branch-level position.
    for k,o in fuses.items():
        if k in branches: positions[(k,-1,'')].append((o,[]))
    return positions,errors


def active_inventory(positions):
    """Exactly one in-service overcurrent relay per electrical position.
    Keep inactive instances in audit only; never infer state from names.
    """
    active = {}; conflicts = []; empty = []
    for pos, entries in sorted(positions.items()):
        on = [(o, blocks) for o, blocks in entries if get(o, 'outserv') == 0]
        unknown = [o for o, blocks in entries if get(o, 'outserv') not in (0, 1)]
        if unknown:
            conflicts.append((pos, 'ESTADO_NO_VERIFICADO', [o for o, blocks in entries]))
        if len(on) > 1:
            conflicts.append((pos, 'MAS_DE_UN_RELE_ACTIVO', [o for o, blocks in on]))
        elif len(on) == 1 and not unknown:
            if on[0][1]:
                active[pos] = on
            else:
                conflicts.append((pos, 'RELE_ACTIVO_SIN_ETAPAS_SOBRECORRIENTE', [on[0][0]]))
        elif not on and not unknown:
            empty.append(pos)
    return active, conflicts, empty


def active_signature(positions):
    return {p: tuple(key(o) for o, blocks in entries) for p, entries in positions.items()}


def route_label(entries):
    # The graph retains IDs, cubicles and branch sides internally. The user
    # sees the original relay names only; no terminal or branch identifiers.
    return ' + '.join(name(o) for o, blocks in entries)


def position_text(pos, entries, branches):
    return route_label(entries)


def route_sequences(branches, pathmap, selected, chosen, positions):
    """Group by branch, then order cubicle sides along source-to-end path.
    Multiple objects at the same position are parallel candidates, not series.
    """
    edgepos=defaultdict(list)
    for p in positions: edgepos[p[0]].append(p)
    start={key(f):chosen[key(f)][3]+(key(chosen[key(f)][2]),) for f in selected}
    source_for={key(f):key(chosen[key(f)][0]) for f in selected}
    groups=defaultdict(list); missing=[]
    for z,path in sorted(pathmap.items()):
        matches=[f for f,p in start.items() if path[:len(p)]==p]
        if len(matches)!=1: continue # upstream common section, not a feeder route
        f=matches[0]; prev=source_for[f]; seq=[]
        for e in path:
            a,b=endpoints(branches[e],True)
            if prev==key(a): order=(0,-1,1);prev=key(b)
            elif prev==key(b): order=(1,-1,0);prev=key(a)
            else: raise ValueError('Ruta discontinua: '+e)
            for i in order:
                seq.extend(sorted(p for p in edgepos[e] if p[1]==i))
        if prev!=z: raise ValueError('Terminal final no coincide: '+z)
        groups[(f,tuple(seq))].append(z)
        if not seq:missing.append((f,z))
    return groups,missing


def show_text(ui,title,text):
    tk=ui.tk;win=tk.Toplevel(ui.root);win.title(title);wrap=fit_dialog(win,1150,680);win.attributes('-topmost',True)
    tk.Label(win,text='Revise y confirme los nombres de las protecciones. Solo se coordinan los objetos en servicio.',wraplength=wrap,justify='left').pack(anchor='w',padx=10,pady=8)
    controls=tk.Frame(win);controls.pack(fill='x',padx=10,pady=3)
    frame=tk.Frame(win);frame.pack(fill='both',expand=True,padx=10)
    t=tk.Text(frame,wrap='word',font=('Consolas',10));t.pack(side='left',fill='both',expand=True)
    sb=tk.Scrollbar(frame,command=t.yview);sb.pack(side='right',fill='y');t.configure(yscrollcommand=sb.set);t.insert('1.0',text);t.configure(state='disabled')
    result=[False]
    def confirm():result[0]=True;win.destroy()
    tk.Button(controls,text='Confirmar',command=confirm).pack(side='right',padx=6,pady=3)
    tk.Button(controls,text='Cancelar',command=win.destroy).pack(side='right',pady=3)
    win.grab_set();ui.root.wait_window(win)
    return result[0]


def routes(branches,roots):
    adj=defaultdict(list)
    for k,o in sorted(branches.items()):
        if get(o,'outserv',0): continue
        if cls(o) in ('ElmCoup','RelFuse') and get(o,'on_off',1)==0: continue
        a,b=closed_terminal(o,0),closed_terminal(o,1)
        if a is None or b is None: continue
        a,b=key(a),key(b)
        adj[a].append((b,k)); adj[b].append((a,k))
    seen={}; parent={}; path={}
    for r in sorted(set(roots)):
        if r in seen: raise ValueError('Dos fronteras conectadas; escenario con aportes multiples')
        seen[r]=r; parent[r]=None; path[r]=(); q=deque([r])
        while q:
            u=q.popleft()
            for v,e in sorted(adj[u]):
                if parent[u]==e: continue
                if v in seen: raise ValueError('Lazo o ramas paralelas energizadas: '+e)
                seen[v]=r; parent[v]=e; path[v]=path[u]+(e,); q.append(v)
    return path

def solve(domains, comparisons, seconds):
    """Exacto sobre rejilla finita, con propagacion AC-3 y DFS. No usa azar.
    comparisons: (primario, respaldo, Ip_falla, Ib_falla, CTI, escenario, falla).
    """
    deadline=time.monotonic()+seconds
    def check():
        if time.monotonic()>deadline: raise Limit()
    constraints=defaultdict(list); adj=defaultdict(set)
    for p,b,ip,ib,cti,s,f in comparisons:
        constraints[(p,b)].append((ip,ib,cti)); adj[p].add(b); adj[b].add(p)
    cache={}
    def compatible(a,x,b,y):
        k=(a,x,b,y)
        if k not in cache:
            ok=True
            for ip,ib,dt in constraints.get((a,b),()):
                t1,t2=trip(x,ip),trip(y,ib)
                if not(math.isfinite(t1) and math.isfinite(t2) and t2-t1+EPS>=dt): ok=False; break
            if ok:
                for ip,ib,dt in constraints.get((b,a),()):
                    t1,t2=trip(y,ip),trip(x,ib)
                    if not(math.isfinite(t1) and math.isfinite(t2) and t2-t1+EPS>=dt): ok=False; break
            if len(cache)<200000: cache[k]=ok
            return ok
        return cache[k]
    def propagate(d,q):
        if any(not v for v in d.values()): return False
        while q:
            check(); a,b=q.popleft(); new=[]
            for x in d[a]:
                check()
                for y in d[b]:
                    check()
                    if compatible(a,x,b,y): new.append(x); break
            if len(new)!=len(d[a]):
                d[a]=new
                if not new: return False
                q.extend((z,a) for z in sorted(adj[a]) if z!=b)
        return True
    def dfs(d):
        check()
        pending=[a for a in d if len(d[a])>1]
        if not pending: return {a:v[0] for a,v in d.items()}
        a=min(pending,key=lambda x:(len(d[x]),-len(adj[x]),x))
        for x in d[a]:
            check(); nd=dict(d); nd[a]=[x]
            if propagate(nd,deque((z,a) for z in sorted(adj[a]))):
                r=dfs(nd)
                if r is not None: return r
        return None
    d={a:list(v) for a,v in domains.items()}
    try:
        if not propagate(d,deque((a,b) for a in sorted(adj) for b in sorted(adj[a]))): return 'INVIABLE_EN_REJILLA',None
        result=dfs(d)
        return ('FACTIBLE_EN_REJILLA',result) if result is not None else ('INVIABLE_EN_REJILLA',None)
    except Limit: return 'BUSQUEDA_INCOMPLETA',None

# El mapeo es explicito: las bibliotecas de fabricante no comparten un
# contrato universal de habilitacion, escala ni ecuacion de tiempo.
def number(o,a):
    v=get(o,a)
    if not isinstance(v,(int,float)) or not math.isfinite(v):
        raise ValueError('Atributo numerico no disponible: '+key(o)+' / '+a)
    return float(v)

def owns(relay,block):
    p=block
    for _ in range(12):
        if p is None: break
        if key(p)==key(relay): return True
        p=p.GetParent()
    return False

def attr_hint(o,attrs):
    out=[]
    for a in attrs:
        v=get(o,a)
        if v is not None:
            try:u=o.GetAttributeUnit(a)
            except Exception:u=''
            out.append('%s=%s [%s]'%(a,v,u))
    return ' | '.join(out)

def flag_ok(st):
    return (get(st['relay'],'outserv')==0 and get(st['block'],'outserv',0)==0
            and number(st['flagobj'],st['flag'])==st['flagval']
            and (st.get('ct') is None or (get(st['ct'],'outserv')!=1 and ct_taps(st['ct'])==st['ct_taps'])))

# V7.2 - configuracion por tabla; las sugerencias nunca prueban el grupo activo.
PICKUP_ATTRS=('Ipset','Ipsetr','Iset','Isetr','Ipickup','pickup')
TIME_ATTRS=('Tpset','Tms','TMS','TDS','Tset','Tdelay','Tmult','Tmultset','tset')
FLAG_ATTRS=('outserv','iopt_en','iopt_on','enabled','on_off','iopt_act','iopt')

def unit(o,a):
    try:return str(o.GetAttributeUnit(a)).strip()
    except Exception:return ''

def nums(o,attrs):
    return [a for a in attrs if isinstance(get(o,a),(int,float)) and math.isfinite(get(o,a))]

def fmt(v):
    return format(v,'.6g') if isinstance(v,(int,float)) and math.isfinite(v) else ''

def precise(v):
    return '%.12g'%v if isinstance(v,(int,float)) and math.isfinite(v) else ''

def ct_candidates(relay):
    # A TC can be a shared slot, or physically located in the same cubicle.
    # Never infer its ratio from loc_name or a type's maximum tap.
    c=ancestor(relay,('StaCubic',)); found={}
    if c is not None:
        found.update(unique(contents(c,'*.StaCt')))
    found.update(unique(contents(relay,'*.StaCt')))
    for o in [relay]+contents(relay,'*.RelMeasure')+contents(relay,'*.RelToc')+contents(relay,'*.RelIoc'):
        for a in ('pdiselm','p_ct','pct','pCT','p_ct1','p_ct2','p_ct3','ct','pmeasure'):
            v=get(o,a)
            for x in v if isinstance(v,(list,tuple)) else [v]:
                if object_class(x,'StaCt'):found[key(x)]=x
    return [v for k,v in sorted(found.items()) if get(v,'outserv')!=1]

def ct_taps(ct):
    if ct is None:return None,None
    def positive(attrs):
        for a in attrs:
            v=get(ct,a)
            try:
                v=float(v)
                if math.isfinite(v) and v>0:return v
            except (TypeError,ValueError):pass
        return None
    p=positive(('ptapset','e:ptapset'))
    sec=positive(('itapset','stapset','e:itapset','e:stapset'))
    return (p,sec) if p is not None and sec is not None else (None,None)

# No se busca la familia en la lista completa de curvas disponibles: solo
# en una referencia o etiqueta de la curva seleccionada de la INSTANCIA.
CURVE_FIELDS=('pcharac','pchar','pcurve','pchr','pChar','pCurve','chr_id',
              'pCharacteristic','pCharac','pcharact','pcha','characteristic','charac','curve','curvename',
              'curve_name','charnam','chr_name','chrnam','chrname','sCurve','schar',
              'i_char','ichar','i_charac','iChar','iopt_char','iopt_chr','iopt_curve','i_curve','iCurve','i_charact','iopt_charac','iopt_characteristic','iCharac','iCharacteristic','chr','chrsel','i_chr',
              'e:pcharac','r:pcharac:loc_name','c:charname','c:curvename',
              'c:chrname','c:chrnam','c:chr_name','e:chrnam','e:charnam','c:charac','c:characteristic','e:curve','e:characteristic',
              'r:pcharac:loc_name','e:pcharac:loc_name','pcharac:loc_name','r:pchar:loc_name','r:pcurve:loc_name',
              'pCharac:loc_name','chrset','i_charset','iopt_tcc','tcc','tccname','pTcc','pTCC','pchatoc','pChatoc','pcharac_id')
MEASURE_FIELDS=('iMeas','iopt_meas','iopt_mtype','i_meas','iopt_cur','iopt_measure',
                'measure','meas_type','measure_type','meastype','sMeasure','iopt_measurand','iopt_in','iopt_signal','iopt_input','iopt','ioper','op_quantity','smeas',
                'ansicode','ansi','Ansi','sansi','sAnsi','sIEC','iec','sSymb','iMeasType','iMeastype','iopt_meastype','iopt_meas_type',
                'iopt_meascur','iMeasure','iQuantity','iopt_quantity','measurand','quantity','operating_quantity','sQuantity',
                '51S1O','51S1S','c:measname','c:meastype','e:meastype','c:quantity')
PRIMARY_FIELDS=('Ipsetp','Ipsetpr','Ipsetpri','Ipsetprim','Ipset_primary',
                'Isetp','Isetpr','Isetpri','c:Ipsetp','c:Ipsetpr','e:Ipsetp','Ipsetpa','Ipsetprimary','c:Ipsetpri','e:Ipsetpri','Ipprim',
                'Ipsetprim','IpsetprA','IpsetpriA','IpsetpA','c:Ipsetprim','e:Ipsetprim','IpsetprimaryA')
RANGE_FIELDS=tuple(a+suffix for a in PICKUP_ATTRS+TIME_ATTRS for suffix in ('min','max','step','_min','_max','_step','Min','Max','Step'))+('Ipmin','Ipmax','Ipstep','Tpmin','Tpmax','Tpstep','Tmin','Tmax','Tstep','Irange','Trange')

def normal(text):
    return ''.join(c for c in unicodedata.normalize('NFKD',str(text)) if not unicodedata.combining(c)).upper()

def desc(o,a):
    try:return str(o.GetAttributeDescription(a) or '')
    except Exception:return ''

def attribute_names(o,seed=()):
    """PF versions differ in the attributes exposed by dir/GetAttributes.
    Only read names that are strings; never invoke setter or calculation here."""
    out=set(seed)
    if o is None:return sorted(out)
    try:out.update(x for x in dir(o) if isinstance(x,str) and not x.startswith('_'))
    except Exception:pass
    try:
        found=o.GetAttributes()
        if isinstance(found,dict):out.update(x for x in found if isinstance(x,str))
        elif isinstance(found,(tuple,list)):out.update(x for x in found if isinstance(x,str))
    except Exception:pass
    return sorted(out)

def probe(o,a):
    if o is None:return None
    try:
        if ':' not in a and hasattr(o,'HasAttribute') and not o.HasAttribute(a):return None
    except Exception:pass
    return get(o,a)

def value_text(v):
    if isinstance(v,(list,tuple)):return ' | '.join(value_text(x) for x in v[:100])
    try:return key(v)
    except Exception:return str(v)

def scalar_text(o,a,v):
    if isinstance(v,str):return v
    if isinstance(v,(int,float)) and not isinstance(v,bool) and math.isfinite(v) and v==int(v):
        v=int(v)
        # Enum descriptions can expose "label:option0:option1:...".
        # Do not map a numeric selector to an arbitrary library vector.
        d=desc(o,a);opts=[x.strip() for x in d.split(':')]
        if len(opts)>2 and 0<=v<len(opts)-1 and all(opts[1:]):
            return opts[v+1]
    return ''

def curve_family(text):
    t=normal(text).replace('_',' ').replace('-',' ')
    t=re.sub(r'\s+',' ',t).strip()
    iec=bool(re.search(r'\bIEC\b',t)); ieee=bool(re.search(r'\b(?:IEEE|ANSI)\b',t))
    if iec and ieee:return ''
    if re.fullmatch(r'(?:DEFINITE TIME|TIEMPO DEFINIDO|DT)',t):return 'DT'
    if iec:
        if re.search(r'\b(?:LONG TIME INVERSE|LONG TIME INV|LONG INVERSE|LI|LTI)\b',t):return 'IEC LI'
        if re.search(r'\b(?:EXTREMELY INVERSE|EXTREMLY INVERSE|EXTREME INVERSE|EXTREMELY INV|EXTREMADAMENTE INVERSA|EI|CURVE C|CLASS C|CLASE C)\b',t):return 'IEC EI'
        if re.search(r'\b(?:VERY INVERSE|VERY INV|MUY INVERSA|VI|CURVE B|CLASS B|CLASE B)\b',t):return 'IEC VI'
        if re.search(r'\b(?:STANDARD INVERSE|STANDARD INV|NORMAL INVERSE|NORMAL INV|NORMALLY INVERSE|NORMALMENTE INVERSA|INVERSA NORMAL|SI|NI|CURVE A|CLASS A|CLASE A)\b',t):return 'IEC SI'
        # The short IEC name "IEC inverse" denotes the normal inverse family;
        # only match the exact standard label, not an arbitrary manufacturer name.
        if re.fullmatch(r'IEC(?: (?:255|60255)(?: (?:3|151))?)? (?:INVERSE|INVERSA|I)',t):return 'IEC SI'
    if ieee:
        if re.search(r'\b(?:EXTREMELY INVERSE|EXTREMLY INVERSE|EXTREME INVERSE|EXTREMELY INV|EXTREMADAMENTE INVERSA|EI)\b',t):return 'IEEE EI'
        if re.search(r'\b(?:VERY INVERSE|VERY INV|MUY INVERSA|VI)\b',t):return 'IEEE VI'
        if re.search(r'\b(?:MODERATELY INVERSE|MODERATE INVERSE|MODERATELY INV|MODERADAMENTE INVERSA|MI)\b',t):return 'IEEE MI'
    return ''


def curve_ref_evidence(obj):
    # Read the selected characteristic object only, not sibling library curves.
    # Additional text is accepted only from explicit family/standard/name fields.
    texts=[('loc_name',name(obj))]
    for a in ('sname','curve_name','curvename','sCurve','sStandard','standard','family','curvefamily','chrnam','charname','characteristic'):
        v=probe(obj,a)
        if v is None:continue
        txt=scalar_text(obj,a,v)
        if txt:texts.append((a,txt))
    fams={curve_family(t) for a,t in texts}-{''}
    return (next(iter(fams)) if len(fams)==1 else ''),texts

CURVE_CACHE={}

def curve_read(block,refresh=False):
    ident=key(block)
    if not refresh and ident in CURVE_CACHE:return CURVE_CACHE[ident]
    found=[]
    attrs=set(CURVE_FIELDS)
    for a in attribute_names(block):
        if re.search(r'char|curv|chr',a,re.I):attrs.add(a)
        elif re.search(r'characteristic|caracteristica|curve|curva',desc(block,a),re.I):attrs.add(a)
    for a in sorted(attrs):
        d=normal(desc(block,a))
        if re.search(r'RESET|RESTABLEC|REPOSIC|AVAILABLE|DISPONIB|LIST OF|LISTA DE',normal(a)+' '+d.split(':')[0]):continue
        v=probe(block,a)
        if v is None:continue
        # A vector is a library of alternatives, not the selected curve.
        if isinstance(v,(list,tuple)):
            # Even a one-item vector can be an available-curves list.
            continue
        if isinstance(v,(int,float,str)):
            txt=scalar_text(block,a,v)
            if not txt:continue
            found.append((a,txt,curve_family(txt),'VALOR/ENUM INSTANCIA'))
        else:
            try:
                nm=name(v); cl=cls(v)
            except Exception:continue
            if cl not in ('TypToc','TypIoc','TypChar','TypRelay','ElmRelay') and (a in CURVE_FIELDS or re.search(r'char|curv|chr',cl,re.I)):
                family,evidence=curve_ref_evidence(v)
                found.append((a,nm,family,key(v)+' | '+str(evidence)))
    # Some versions expose a selector and a library vector. A numeric code
    # alone is insufficient. Resolve an index only if the metadata explicitly
    # specifies its base; otherwise retain the library alternatives in the audit.
    typ=probe(block,'typ_id')
    if not any(f[2] for f in found) and typ is not None:
        for selector in ('i_char','ichar','i_charac','iChar','iopt_char','iopt_chr','iopt_curve','i_curve','i_charact','iopt_charac','i_chr','chrsel','pcharac'):
            v=probe(block,selector);d=normal(desc(block,selector))
            if not isinstance(v,(int,float)) or isinstance(v,bool) or not math.isfinite(v) or v!=int(v):continue
            base=0 if re.search(r'ZERO.BASED|0.BASED|STARTS AT 0|DESDE 0|BASE 0',d) else 1 if re.search(r'ONE.BASED|1.BASED|STARTS AT 1|DESDE 1|BASE 1',d) else None
            if base is None:continue
            for a in ('pcharac','pchar','pcurve','pchr'):
                vv=probe(typ,a);i=int(v)-base
                if not isinstance(vv,(list,tuple)) or not 0<=i<len(vv):continue
                try:nm=name(vv[i]);ref=key(vv[i])
                except Exception:continue
                found.append((selector+' -> typ_id.'+a,nm,curve_family(nm),ref))
    hits={f[2] for f in found if f[2]}
    # Conflicting candidate labels require confirmation.
    unresolved_ref=any(f[0] in ('pcharac','pCharac','pcharact') and not f[2] and f[3]!='VALOR/ENUM INSTANCIA' for f in found)
    # A directly read path to the same selected object can provide its label.
    if unresolved_ref and len(hits)==1 and any(f[0] in ('r:pcharac:loc_name','e:pcharac:loc_name','pcharac:loc_name') and f[2] in hits for f in found):
        unresolved_ref=False
    result=(next(iter(hits)) if len(hits)==1 and not unresolved_ref else '',found)
    CURVE_CACHE[ident]=result
    return result

def suggested_curve(block):return curve_read(block)[0]

def suggested_ansi(block):
    n=name(block).upper().strip(); inv=cls(block)=='RelToc'
    if n.startswith(('EF','51N','50N','51G','50G','51SG','50SG','50IG','51IG','SEF')):return '51N' if inv else '50N'
    if n.startswith(('OC','51P','50P')) or n in ('51','50'):return '51' if inv else '50'
    if n.startswith(('46','49','NPS','47','27','59','50Q','51Q')):return 'OTRA'
    if n in ('LOAD ENC I THRESHOLD','LOAD ENCROACHMENT I THRESHOLD'):return 'OTRA'
    # The SEL451 51S elements have configurable operating quantities;
    # do not assume phase or residual from the element name.
    texts=[]
    for o in (block,probe(block,'typ_id')):
        if o is None:continue
        attrs=set(MEASURE_FIELDS)
        for a in attribute_names(o):
            if re.search(r'meas|quant|operating.?quantity|ansi|symb',a,re.I):attrs.add(a)
        for a in sorted(attrs):
            d=normal(desc(o,a)).split(':')[0]
            if re.search(r'AVAILABLE|DISPONIB|LIST OF|LISTA DE|RESET',normal(a)+' '+d):continue
            v=probe(o,a)
            if v is not None:
                txt=scalar_text(o,a,v)
                if txt:texts.append(normal(txt))
    t=' | '.join(texts)
    ground=bool(re.search(r'\b(?:50N|51N|50G|51G|RESIDUAL|ZERO SEQUENCE|TIERRA|NEUTRAL|NEUTRO|3I0L?|3I0[12])\b',t))
    phase=bool(re.search(r'\b(?:50P|51P|PHASE CURRENT|PHASE OVERCURRENT|PHASE MAX|MAXIMUM PHASE|CORRIENTE DE FASE|FASE|IMAXL?|IMAX[12])\b',t))
    negative=bool(re.search(r'\b(?:NEGATIVE SEQUENCE|SECUENCIA NEGATIVA|3I2L?|3I2[12])\b',t))
    if negative:return '' # active selectable quantity needs explicit classification; no silent omission
    if ground and not phase:return '51N' if inv else '50N'
    if phase and not ground:return '51' if inv else '50'
    # Load encroachment is not a direct overcurrent trip. Keep it for
    # explicit confirmation if active; don't silently discard a logic gate.
    return ''

def native_primary_read(block):
    attrs=set(PRIMARY_FIELDS+('cpIpset','c:cpIpset'))
    for a in attribute_names(block):
        if re.search(r'ipset|iset|pickup',a,re.I):attrs.add(a)
    found=[]
    for a in sorted(attrs):
        v=get(block,a)
        u=unit(block,a).lower().replace(' ','') if v is not None else ''
        if isinstance(v,(int,float)) and math.isfinite(v) and v>0 and u in ('pri.a','prim.a','primarya','a(prim)','a(primary)'):
            found.append((a,float(v)))
    return found

# Motor de lectura generico V7: inspeccion de atributos y referencias en solo lectura.
# La API no garantiza enumerar todos los campos de todas las bibliotecas.
# No se escribe en tipos ni se infiere una curva de una lista de alternativas.
RANGE_SEEDS = tuple(dict.fromkeys(RANGE_FIELDS + (
    'sIrange','sTrange','sTprange','Irange','Trange','Tprange','Tmsrange','TDSrange',
    'Isetrange','Ipsetrange','Tsetrange','Tpsetrange','sIset','sIpset','sTset','sTpset',
    'IsetRange','IpsetRange','TsetRange','TpsetRange','sIrng','sTrng','sTprng','I_rng','T_rng',
    'irange','trange','tprange','sIrange1','sTrange1','sRangeI','sRangeT','RangeI','RangeT',
    'sRangeIp','sRangeTp','sI','sT','sTp','sIsetrange','sTsetrange','sTpsetrange',
    'iopt_Irange','iopt_Trange','iopt_Tprange','iopt_Iunit','iopt_Tunit','iopt_I','iopt_T',
    'iopt_Iset','iopt_Tset','iopt_Tpset','iopt_Irangeunit','iopt_Trangeunit','Iunit','Tunit',
    'i_unit','t_unit','sIunit','sTunit','iopt_unit','iopt_iunit','iopt_tunit','iunit','tunit',
    'sIrangeunit','sTrangeunit','unitI','unitT','iopt_cunit','iopt_tunit','iopt_pu',
    'iopt_char','i_char','ichar','iopt_chr','pcharac','pcharac:loc_name',
    'pcharac_id','pcharac1','pcharac2','pcharac3','pcharacref','pcharac:typ_id',
    'pcharac:loc_name','pCharac','pchar','pcurve','pchr','pchatoc','pChatoc',
    'pmeasure','pmeas','pinput','pInput','pSignal','pSig','pblock','pBlk','pdiselm',
    'p_ct','pct','pCT','p_ct1','p_ct2','p_ct3','ct','pmeasurand','pInputs','typ_id',
    'rIpset','rTp','rTset','iunit','imcunit','tmcunit','c_sfansi','c_type','cpIpset','ctratio','cctprim','cctsec','idir','i_type','vmat','expr','imin','imax','tmin','ModFrame','Tshift','Tadder','minresptime','udeftmin','udeftmax','cptotime','Ts','iincTs','tmultiplier','tshifter','loc_name','ptapset','itapset','stapset','e:ptapset','e:itapset','primtaps','sectaps',
    'k','K','alpha','Alpha','A','B','p','P','a','b','c','equation','formula','sFormula',
    'sEquation','sFunction','function','func','imin','imax','tmin','tmax','iopt','iopt_type',
    'sSymb','sIEC','sANSI','ansi','i_symb','iopt_ansi','iopt_iec','iopt_meas','iopt_input',
    'iopt_in','iopt_phase','iopt_current','iopt_quantity','iopt_oper','sInput','sIn','sQuantity')))


def ref_object(v):
    try:
        key(v); cls(v)
        return True
    except Exception:return False


def compact(t):return re.sub(r'[^A-Z0-9]+','',normal(t))


def field_label(o,a):
    return normal(desc(o,a).split(':')[0])


def field_semantic(o,a):
    return normal(a+' '+desc(o,a).split(':')[0])


class ProtectionReader:
    def __init__(self):
        self.snapshots={};self.range_evidence={};self.curve_evidence={}
    def clear(self):
        self.snapshots.clear();self.range_evidence.clear();self.curve_evidence.clear()
    def fields(self,o,refresh=False):
        if not ref_object(o):return {}
        ident=key(o)
        if not refresh and ident in self.snapshots:return self.snapshots[ident]
        seeds=set(RANGE_SEEDS+CURVE_FIELDS+MEASURE_FIELDS+PRIMARY_FIELDS+PICKUP_ATTRS+TIME_ATTRS+FLAG_ATTRS)
        # Different releases expose different introspection methods. Enumerate if present.
        attrs=set(attribute_names(o,seeds))
        for method in ('GetAttributeList','GetAttributeNames'):
            try:
                v=getattr(o,method)()
                if isinstance(v,dict):v=list(v)
                if isinstance(v,(list,tuple)):attrs.update(x for x in v if isinstance(x,str))
            except Exception:pass
        rows={}
        for a in sorted(attrs):
            if a.startswith('_') or a.startswith('m:') or a.startswith('s:'):continue
            v=probe(o,a)
            if v is not None:rows[a]=(v,unit(o,a),desc(o,a))
        self.snapshots[ident]=rows
        return rows
    def block_types(self,b):
        target='TypToc' if cls(b)=='RelToc' else 'TypIoc'
        direct={}
        for a,(v,u,d) in self.fields(b).items():
            if ref_object(v) and cls(v)==target:direct[key(v)]=v
        t=probe(b,'typ_id')
        if ref_object(t) and cls(t)==target:return [t]
        if len(direct)==1:return list(direct.values())
        # A slot name match in the exact relay type is a fallback only when unique.
        # Never search other unrelated library devices.
        relay=ancestor(b,('ElmRelay',)); rt=probe(relay,'typ_id') if relay is not None else None
        if not ref_object(rt):return []
        matches=unique(x for x in contents(rt,'*.'+target) if name(x)==name(b))
        return list(matches.values()) if len(matches)==1 else []
    def audit_objects(self,b):
        # Bounded graph exploration: retain alternatives for diagnosis only.
        q=deque([(b,'INSTANCIA',0)]+[(t,'TIPO_ETAPA',0) for t in self.block_types(b)])
        seen=set()
        while q and len(seen)<100:
            o,role,depth=q.popleft()
            if not ref_object(o) or key(o) in seen:continue
            seen.add(key(o));yield o,role
            if depth>=3:continue
            for a,(v,u,d) in self.fields(o).items():
                if not re.search(r'char|curv|chr|range|rang|typ|meas|medid|input|signal|slot|bloque|block|formula|ecuac|tcc|^p',a+' '+d,re.I):continue
                for x in v if isinstance(v,(list,tuple)) else [v]:
                    if not ref_object(x):continue
                    if cls(x).startswith(('Typ','Rel','StaCt','Cha')):q.append((x,'REF '+a,depth+1))
    def range(self,b,attr,scale,initial,allowzero=False):
        ident=(key(b),attr,scale,allowzero)
        if ident in self.range_evidence:return self.range_evidence[ident][0]
        kind='I' if attr in PICKUP_ATTRS else 'T'
        expected=unit(b,attr); candidates=[];rejected=[]
        exact = native_domain_v71(self,b,attr,scale,initial,allowzero)
        if exact is not None:
            self.range_evidence[ident]=exact
            return exact[0]
        # Source priority: instance then its exact block type. Read type references,
        # not the ranges of sibling functions in the same relay.
        for o in [b]+self.block_types(b):
            fields=self.fields(o);local=[]
            for a,(v,u,d) in fields.items():
                if not range_field(o,a,kind,cls(b)=='RelToc'):continue
                spec=parse_library_range(v,d)
                if spec is None:
                    rejected.append((key(o),a,value_text(v),u,d,'FORMATO NO RESUELTO'));continue
                try:
                    ru,ev=range_unit(o,a,kind,fields,expected)
                    factor=range_factor(ru,expected,scale,kind,b,attr)
                    converted=scale_spec(spec,factor)
                    if not valid_spec(converted,allowzero):raise ValueError('limites invalidos')
                    if not spec_contains(converted,initial,approx=True):raise ValueError('ajuste actual fuera del dominio declarado')
                    local.append((converted,key(o),a,value_text(v),ru,ev))
                except ValueError as e:rejected.append((key(o),a,value_text(v),u,d,str(e)))
            # Also handle native independent min/max/step attributes.
            for base in (attr,attr.lower(), 'Ip' if kind=='I' else 'Tp' if cls(b)=='RelToc' else 'T'):
                for suff in (('min','max','step'),('_min','_max','_step'),('Min','Max','Step')):
                    aa=[base+s for s in suff];vv=[fields.get(a) for a in aa]
                    if not all(v is not None and isinstance(v[0],(int,float)) for v in vv):continue
                    try:
                        factors=[range_factor(v[1],expected,scale,kind,b,attr) for v in vv]
                        if not all(math.isclose(factors[0],f) for f in factors):continue
                        converted=('step',tuple(float(v[0])*factors[0] for v in vv))
                        if valid_spec(converted,allowzero) and spec_contains(converted,initial,approx=True):local.append((converted,key(o),'/'.join(aa),str([v[0] for v in vv]),vv[0][1],'MIN/MAX/PASO'))
                    except ValueError:continue
            if local:
                candidates.extend(local)
                # Do not silently choose between contradictory ranges at the same level.
                break
        distinct={spec_text(x[0]) for x in candidates}
        result=next(iter(distinct)) if len(distinct)==1 else ''
        self.range_evidence[ident]=(result,candidates,rejected)
        return result


READER=ProtectionReader()


def range_field(o,a,kind,inverse):
    t=field_semantic(o,a);c=compact(a)
    if re.search(r'RESET|RESTOR|RESTABL|REPOSIC|STARTING|PICKUP TIME|TIEMPO DE ARRANQUE|BLOCK|BLOQUE|MAXIMUM TRIP|MINIMUM TRIP|CURVE RANGE|UNIDAD|\bUNIT\b',t):return False
    # Range strings/vectors may have no usable description in older releases.
    i_names={'IRANGE','SIRANGE','IPRANGE','SIPRANGE','IRNG','SIRNG','ISETRANGE','SISETRANGE','IPSETRANGE','SIPSETRANGE','IRANGE1','SIRANGE1','RANGEI','SRANGEI','RANGEIP','SRANGEIP','SISET','SIPSET'}
    t_names={'TRANGE','STRANGE','TRNG','STRNG','TPRANGE','STPRANGE','TPRNG','STPRNG','TMSRANGE','TDSRANGE','TSETRANGE','STSETRANGE','TPSETRANGE','STPSETRANGE','RANGET','SRANGET','RANGETP','SRANGETP','STSET','STPSET'}
    is_range=bool(re.search(r'RANGE|RANGO|INTERVALO|SETTING VALUES|VALORES (?:DE AJUSTE|PERMITIDOS)',t))
    is_current=bool(re.search(r'CURRENT|CORRIENTE|PICKUP|ARRANQUE',t))
    is_time=bool(re.search(r'TIME|TIEMPO|DIAL|MULTIPLI|TMS|TDS|RETARDO',t))
    if kind=='I':return c in i_names or (is_range and is_current and not is_time)
    if inverse and c in {'TRANGE','STRANGE','TSETRANGE','STSETRANGE','STSET'} and re.search(r'DELAY|RETARDO|\[S\]',t):return False
    return c in t_names or (is_range and is_time and not is_current)


NUMPAT=r'[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?'

def parse_library_range(v,description=''):
    if isinstance(v,(list,tuple)):
        if not v or not all(isinstance(x,(float,int)) and not isinstance(x,bool) and math.isfinite(x) for x in v):return None
        # Vectors are discrete only when metadata says so, never curve vectors.
        if re.search(r'DISCRETE|DISCRET|LIST|LISTA|VALUES|VALORES',normal(description)):
            return ('list',tuple(sorted(set(map(float,v)))))
        return None
    if not isinstance(v,str):return None
    s=v.strip().replace('–','-').replace('−','-').replace('—','-').replace(' ','')
    # PF stepped syntax: min-max;step. Decimal comma supported in that syntax.
    if ';' in s:s=s.replace(',','.')
    m=re.fullmatch('('+NUMPAT+')-('+NUMPAT+')[;:]('+NUMPAT+')',s)
    if m:return ('step',tuple(map(float,m.groups())))
    m=re.fullmatch('('+NUMPAT+')-('+NUMPAT+')',s)
    if m:return ('continuous',tuple(map(float,m.groups())))
    if re.fullmatch(NUMPAT,s):return ('list',(float(s),))
    if ';' in s and all(re.fullmatch(NUMPAT,x) for x in s.split(';')):
        return ('list',tuple(sorted(set(map(float,s.split(';'))))))
    return None


def normalized_unit(s):
    t=compact(s)
    if t in ('PU','PERUNIT','PORUNIDAD'):return 'pu'
    if t in ('A','AMP','AMPS','AMPERE','AMPERES','AMPERIOS'):return 'a'
    if t in ('SECA','ASEC','ASECONDARY','SECONDARYA','ASECUNDARIO','ASECUNDARIOS','SECUNDARIOA'):return 'sec.a'
    if t in ('PRIA','PRIMA','APRIM','APRIMARY','PRIMARYA','APRIMARIO','APRIMARIOS','PRIMARIOA'):return 'prim.a'
    if t in ('KA','PRIMKA','KAPRIM'):return 'ka'
    if t in ('S','SEC','SECONDS','SEG','SEGUNDOS'):return 's'
    if t in ('MS','MILLISECONDS','MILISEGUNDOS'):return 'ms'
    if t in ('PERCENT','PORCENTAJE') or str(s).strip()=='%':return '%'
    if t in ('','1','DIMENSIONLESS','ADIMENSIONAL','DIAL','TMS','TDS'):return 'none'
    return 'unknown'


def range_unit(o,a,kind,fields,expected):
    v,u,d=fields[a];nu=normalized_unit(u)
    if nu not in ('none','unknown'):return u,'UNIDAD DEL ATRIBUTO'
    possible=[]
    for k,(vv,uu,dd) in fields.items():
        if k==a:continue
        sem=field_semantic(o,k);cc=compact(k)
        if not ('UNIT' in sem or 'UNIDAD' in sem or cc in ('IOPTIRANGE','IOPTTRANGE','IOPTTPRANGE','IOPTISET','IOPTTSET','IOPTTPSET')):continue
        is_i=bool(re.search(r'CURRENT|CORRIENTE|PICKUP',sem)) or cc in ('IUNIT','SIUNIT','IOPTIUNIT','IOPTIRANGE','IOPTIRANGEUNIT','IOPTISET','UNITI','SIRANGEUNIT')
        is_t=bool(re.search(r'TIME|TIEMPO|DIAL|MULTIPLI|RETARDO',sem)) or cc in ('TUNIT','STUNIT','IOPTTUNIT','IOPTTRANGE','IOPTTPRANGE','IOPTTRANGEUNIT','IOPTTSET','IOPTTPSET','UNITT','STRANGEUNIT')
        if (kind=='I' and not is_i) or (kind=='T' and not is_t):continue
        text=scalar_text(o,k,vv)
        if text and normalized_unit(text) not in ('unknown','none'):possible.append((text,k))
    units={normalized_unit(x[0]) for x in possible}
    if len(units)>1:raise ValueError('Unidades de rango ambiguas: '+str(possible))
    if len(units)==1:return possible[0][0],'UNIDAD ASOCIADA '+possible[0][1]
    # Some PF strings expose the same physical setting unit only on the instance.
    # This is a documented inference in the audit; global confirmation must verify it.
    if normalized_unit(expected)!='unknown':return expected,'UNIDAD DE INSTANCIA (INFERIDA: CONFIRMAR EN LIBRERIA)'
    raise ValueError('Unidad de rango no resuelta')


def range_factor(source,target,scale,kind,b,attr):
    a,z=normalized_unit(source),normalized_unit(target)
    if a==z and a!='unknown':return scale
    if kind=='T':
        if a=='s' and z=='ms':return scale*1000
        if a=='ms' and z=='s':return scale*.001
        if a=='%' and z in ('none','pu'):return scale*.01
        if z=='%' and a in ('none','pu'):return scale*100
        if a in ('none','pu') and z in ('none','pu'):return scale
    else:
        if a=='prim.a':return 1.
        if a=='ka' and z=='prim.a':return 1000.
        if a=='sec.a' and z=='pu':
            v=number(b,attr);sec=number(b,'Ipsetr')
            if v>0 and sec>0 and normalized_unit(unit(b,'Ipsetr'))=='sec.a':return scale*v/sec
        if a=='a' and z in ('sec.a','prim.a'):
            raise ValueError('A sin base primaria/secundaria explicita')
        if a=='pu' and z=='sec.a':
            v=number(b,'Ipset');sec=number(b,'Ipsetr')
            if v>0 and sec>0:return scale*sec/v
    raise ValueError('Unidad de rango incompatible: '+str(source)+' / '+str(target))


def scale_spec(spec,factor):return spec[0],tuple(v*factor for v in spec[1])

def spec_text(spec):
    k,v=spec
    prefix='' if k=='step' else 'lista:' if k=='list' else 'continuo:'
    return prefix+','.join(precise(x) for x in v)

def read_spec(s):
    s=str(s).strip();k='step'
    if s.startswith('lista:'):k='list';s=s[6:]
    elif s.startswith('continuo:'):k='continuous';s=s[9:]
    return k,tuple(map(float,s.split(',')))

def valid_spec(spec,allowzero=False):
    k,v=spec
    if not v or not all(math.isfinite(x) for x in v):return False
    floor=0 if allowzero else EPS
    if k=='list':return min(v)>=floor and len(v)==len(set(v))
    if k=='continuous':return len(v)==2 and floor<=v[0]<=v[1]
    return len(v)==3 and floor<=v[0]<=v[1] and v[2]>0

def spec_contains(spec,x,approx=False):
    k,v=spec;tol=max(1e-7,abs(x)*2e-7) if approx else max(1e-8,abs(x)*1e-9)
    if k=='list':return any(abs(x-y)<=tol for y in v)
    lo,hi=v[:2]
    if not lo-tol<=x<=hi+tol:return False
    return k=='continuous' or abs(x-(lo+round((x-lo)/v[2])*v[2]))<=tol


def subset_spec(a,b):
    # Manual restrictions cannot enlarge or leave the verified library lattice.
    ka,va=a;kb,vb=b
    if ka=='list':return all(spec_contains(b,x,True) for x in va)
    if not spec_contains(b,va[0],True) or not spec_contains(b,va[1],True):return False
    if kb=='continuous':return True
    if ka=='continuous':return va[0]==va[1]
    if kb=='step':return abs(va[2]/vb[2]-round(va[2]/vb[2]))<1e-7
    n=int((va[1]-va[0])/va[2]+1e-8)+1
    return n<=len(vb) and all(spec_contains(b,va[0]+j*va[2],True) for j in range(n))


def select_axis(spec,limit,initial,lower=0.,anchors=()):
    # No giant lists; choose reproducible grid points only AFTER electrical data.
    # Return whether all permissible values in this axis were enumerated.
    kind,v=spec;tol=1e-8
    if kind=='list':
        values=sorted(x for x in v if x+tol>=lower)
        if len(values)<=limit:return values,True
        def idx(x):return min(range(len(values)),key=lambda i:(abs(values[i]-x),i))
        n=len(values);indices={0,n-1,idx(initial)}
        for a in anchors:
            if len(indices)<limit:indices.add(idx(a))
        for j in range(limit):
            if len(indices)>=limit:break
            indices.add(round(j*(n-1)/max(1,limit-1)))
        return [values[i] for i in sorted(indices)],False
    lo,hi=v[:2]
    if hi+tol<lower:return [],True
    if kind=='continuous':
        lo=max(lo,lower);xs={lo,hi,min(hi,max(lo,initial))}
        for a in anchors:
            if len(xs)<limit:xs.add(min(hi,max(lo,a)))
        for j in range(limit):
            if len(xs)>=limit:break
            xs.add(lo+(hi-lo)*j/max(1,limit-1))
        return sorted(xs),lo==hi
    step=v[2];first=max(0,int(math.ceil((lower-lo)/step-1e-8)));last=int(math.floor((hi-lo)/step+1e-8))
    if last<first:return [],True
    n=last-first+1
    def val(j):return round(lo+j*step,12)
    if n<=limit:return [val(j) for j in range(first,last+1)],True
    def idx(x):return max(first,min(last,round((x-lo)/step)))
    indices={first,last,idx(initial)}
    for a in anchors:
        if len(indices)<limit:indices.add(idx(a))
    for j in range(limit):
        if len(indices)>=limit:break
        indices.add(first+round(j*(last-first)/max(1,limit-1)))
    return [val(j) for j in sorted(indices)],False

# Curves: use selected object references, not sibling alternatives.
OLD_CURVE_READ=curve_read
OLD_ANSI=suggested_ansi


def curve_label_extended(t):
    f=curve_family(t)
    if f:return f
    # Strip common standard number suffixes before matching exact labels.
    s=normal(t).replace('_',' ').replace('-',' ')
    s=re.sub(r'\s+',' ',s).strip()
    if re.fullmatch(r'IEC(?: (?:255|60255)(?: (?:3|151))?)? (?:STANDARD|NORMAL|NORMALLY) (?:INV|INVERSE|INVERSA)(?: \(?(?:SI|NI)\)?)?',s):return 'IEC SI'
    return ''


def selected_curve_object(o,visited=None,depth=0):
    if not ref_object(o) or depth>3:return '',[]
    visited=set() if visited is None else visited
    if key(o) in visited:return '',[]
    visited.add(key(o));evidence=[];hits=set();unknown=False
    # TypChar and TypChatoc may be actual selected characteristics. Their
    # class name alone does not prove a specific mathematical family.
    if cls(o) in ('TypToc','TypIoc','TypRelay','ElmRelay'):return '',[]
    f=curve_label_extended(name(o));evidence.append(('loc_name',name(o),f,key(o)))
    if f:hits.add(f)
    for a,(v,u,d) in READER.fields(o).items():
        sem=field_semantic(o,a)
        if not re.search(r'CURV|CHAR|CHR|STANDARD|FAMILY|FAMILIA|NORMA|FORMULA|EQUATION|ECUACION|FUNCTION|FUNCION',sem):continue
        if re.search(r'RESET|RESTABL|AVAILABLE|DISPONIB|ALTERNAT|LIST OF|LISTA DE|MAXIMUM|MINIMUM|MAXIMA|MINIMA',sem):continue
        if isinstance(v,(list,tuple)):continue
        if ref_object(v):
            if cls(v).startswith(('TypCha','RelChar')):
                ff,ee=selected_curve_object(v,visited,depth+1);evidence.extend(ee)
                if ff:hits.add(ff)
            continue
        txt=scalar_text(o,a,v)
        if txt:
            ff=curve_label_extended(txt);evidence.append((a,txt,ff,key(o)))
            if ff:hits.add(ff)
    # Recognize a custom equation only with explicit native mathematical form.
    # The solver supports TMS*(k/(M**p-1)+B); do not infer arbitrary coefficients.
    fields=READER.fields(o)
    equations=[str(v) for a,(v,u,d) in fields.items() if isinstance(v,str) and re.search(r'FORMULA|EQUATION|ECUACION|FUNCION|FUNCTION',field_semantic(o,a))]
    for formula in equations:
        expr=re.sub(r'\s+','',formula.upper().replace('**','^')).replace('×','*')
        # Restrict to explicitly specified normalized-current equations. Other
        # manufacturer curve models or clipping require further verification.
        if expr not in ('TMS*(K/(M^ALPHA-1)+B)','TDS*(A/(M^P-1)+B)','TMS*K/(M^ALPHA-1)','TDS*A/(M^P-1)',
                        'TMS*(K/(M^P-1)+B)','TMS*K/(M^P-1)'):continue
        def coefficient(names):
            vs=[float(fields[a][0]) for a in names if a in fields and isinstance(fields[a][0],(int,float)) and math.isfinite(fields[a][0])]
            return vs[0] if vs and all(math.isclose(x,vs[0],rel_tol=1e-8) for x in vs) else None
        k=coefficient(('k','K')) if 'K/' in expr else coefficient(('A','a'))
        p=coefficient(('alpha','Alpha')) if 'ALPHA' in expr else coefficient(('p','P'))
        c=coefficient(('B','b')) if '+B' in expr else 0.
        if k is None or p is None or c is None or k<=0 or p<=0 or c<0:continue
        coeff=(k,p,c)
        matching=[n for n,x in CURVES.items() if all(math.isclose(a,b,rel_tol=1e-7,abs_tol=1e-9) for a,b in zip(x,coeff))]
        if matching: hits.add(matching[0]);evidence.append(('ECUACION',formula,matching[0],str(coeff)))
        else:
            # If the name claims a standard but the explicit coefficients disagree,
            # retain ambiguity instead of silently applying the standard formula.
            label='NATIVA '+name(o)+' ['+','.join(precise(x) for x in coeff)+']'
            CURVES[label]=coeff;hits.add(label);evidence.append(('ECUACION',formula,label,str(coeff)))
    return (next(iter(hits)) if len(hits)==1 else ''),evidence


def selected_curve_field(o,a):
    sem=field_semantic(o,a);c=compact(a)
    if re.search(r'RESET|RESTABL|REPOSIC|AVAILABLE|DISPONIB|ALTERNAT|LIST OF|LISTA DE|MAXIMUM|MINIMUM|MAXIMA|MINIMA',sem):return False
    if c.startswith(('IOPT','I','P','S','C','E','R')) and re.search(r'CHAR|CURV|CHR|TCC',c):return True
    return bool(re.search(r'CHARACTERISTIC|CARACTERISTICA|CURVE|CURVA',sem))


def curve_read(block,refresh=False):
    ident=key(block)
    if not refresh and ident in READER.curve_evidence:return READER.curve_evidence[ident]
    if refresh:
        READER.fields(block,True)
        for t in READER.block_types(block):READER.fields(t,True)
    c=selected_native_curve(block)
    if c is not None:
        label=curve_label_extended(name(c))
        evidence=[('pcharac',name(c),label,key(c)),('i_type',get(c,'i_type'),'','TIPO FUNCION'),('vmat',value_text(get(c,'vmat')),'','COEFICIENTES'),('rTp',get(c,'rTp'),'','RANGO TEMPORAL')]
        READER.curve_evidence[ident]=(label,evidence)
        return label,evidence
    evidence=[];hits=set();unresolved=[];selectors=[]
    fields=READER.fields(block)
    for a,(v,u,d) in fields.items():
        if not selected_curve_field(block,a):continue
        if isinstance(v,(list,tuple)):continue
        if ref_object(v):
            if cls(v) in ('TypToc','TypIoc','TypRelay','ElmRelay'):continue
            if refresh:READER.fields(v,True)
            f,ev=selected_curve_object(v);evidence.append((a,name(v),f,key(v)));evidence.extend(ev)
            if f:hits.add(f)
            elif compact(a) in ('PCHARAC','PCHAR','PCURVE','PCHR','PCHATOC'):unresolved.append(key(v))
        else:
            txt=scalar_text(block,a,v);f=curve_label_extended(txt) if txt else ''
            if txt:evidence.append((a,txt,f,'INSTANCIA'))
            if f:hits.add(f)
            if isinstance(v,(int,float)) and not isinstance(v,bool) and math.isfinite(v) and v==int(v):selectors.append((a,int(v),d))
    # A type can define one fixed characteristic, or many alternatives. A fixed
    # scalar is used only if metadata identifies a fixed characteristic, or if
    # a selected index is explicitly matched to a list with documented base.
    for typ in READER.block_types(block):
        for a,(v,u,d) in READER.fields(typ).items():
            if not selected_curve_field(typ,a):continue
            if isinstance(v,(list,tuple)):
                if not v or not all(ref_object(x) for x in v):continue
                evidence.append((a,value_text(v),'','ALTERNATIVAS '+key(typ)))
                for sel,index,dd in selectors:
                    text=normal(dd)
                    base=0 if re.search(r'ZERO.BASED|0.BASED|STARTS AT 0|DESDE 0|BASE 0',text) else 1 if re.search(r'ONE.BASED|1.BASED|STARTS AT 1|DESDE 1|BASE 1',text) else None
                    if base is None or not 0<=index-base<len(v):continue
                    f,ev=selected_curve_object(v[index-base]);evidence.extend(ev);evidence.append((sel+' -> '+a,name(v[index-base]),f,key(typ)))
                    if f:hits.add(f)
            elif ref_object(v) and re.search(r'FIXED|FIJ[AO]|UNCHANGEABLE|NO MODIFICABLE',normal(d)) and not selectors:
                f,ev=selected_curve_object(v);evidence.extend(ev);evidence.append((a,name(v),f,'FIJA '+key(typ)))
                if f:hits.add(f)
    # Older known reference paths remain useful only as independent evidence.
    legacy_f,legacy_ev=OLD_CURVE_READ(block,refresh=refresh)
    evidence.extend(legacy_ev)
    if legacy_f:hits.add(legacy_f)
    if unresolved and not any(compact(a) in ('RPCHARACLOCNAME','EPCHARACLOCNAME','PCHARACLOCNAME') and f in hits for a,txt,f,src in evidence):
        result=''
    else:result=next(iter(hits)) if len(hits)==1 else ''
    READER.curve_evidence[ident]=(result,evidence)
    return result,evidence


def suggested_ansi(block):
    original=OLD_ANSI(block)
    if original=='OTRA' and name(block).upper().strip() in ('LOAD ENC I THRESHOLD','LOAD ENCROACHMENT I THRESHOLD'):return 'OTRA'
    ansi=str(get(block,'c_sfansi','')).strip().upper()
    measure=normal(get(block,'c_type',''))
    if ansi in ('46','49','47','27','59'):return 'OTRA'
    if ansi in ('50','51','50N','51N','50G','51G','50P','51P'):
        phase=bool(re.search(r'TRIFASICO|THREE.PHASE|PHASE CURRENT',measure))
        ground=bool(re.search(r'TIERRA|RESIDUAL|3\*?I0|NEUTRO|GROUND',measure))
        is_ground=ansi.endswith(('N','G'))
        if (ground and not is_ground) or (phase and is_ground) or (not ground and not phase):return ''
        return ('51' if cls(block)=='RelToc' else '50')+('N' if is_ground else '')
    if original:return original
    inv=cls(block)=='RelToc';texts=[]
    # Read actual measuring inputs (one selected reference only), not candidate lists.
    for o,role in READER.audit_objects(block):
        if role.startswith('REF ') and not re.search(r'MEAS|MEDID|INPUT|SIGNAL|QUANT|PDIS|PCT',role,re.I):continue
        if role.startswith('REF '):texts.append(name(o))
        for a,(v,u,d) in READER.fields(o).items():
            sem=field_semantic(o,a)
            if not re.search(r'MEAS|MEDID|QUANT|ANSI|SYM[B]?|SIMBOLO|INPUT|ENTRADA|OPERATING',sem):continue
            if re.search(r'AVAILABLE|DISPONIB|LIST OF|LISTA DE|RESET|RESTABL',sem):continue
            if isinstance(v,(list,tuple)):continue
            txt=name(v) if ref_object(v) and re.search(r'MEAS|MEDID|INPUT|SIGNAL',sem) else scalar_text(o,a,v)
            if txt:texts.append(txt)
    t=normal(' | '.join(texts))
    ground=bool(re.search(r'\b(?:50N|51N|50G|51G|RESIDUAL|ZERO SEQUENCE|TIERRA|NEUTRAL|NEUTRO|3I0L?|3I0[12])\b',t))
    phase=bool(re.search(r'\b(?:50P|51P|PHASE CURRENT|PHASE OVERCURRENT|MAXIMUM PHASE|CORRIENTE DE FASE|FASE|IMAXL?|IMAX[12]|THREE PHASE|TRIFASICO)\b',t))
    negative=bool(re.search(r'NEGATIVE SEQUENCE|SECUENCIA NEGATIVA|3I2',t))
    if not negative and ground!=phase:return ('51N' if inv else '50N') if ground else ('51' if inv else '50')
    return ''


# V7.2: authoritative fields confirmed by the live-model CSV export.
# Direct GetAttribute also supports derived attributes that HasAttribute/dir may omit.
def selected_native_curve(b):
    for a in ('pcharac','e:pcharac'):
        c=get(b,a)
        if ref_object(c) and cls(c)=='TypChatoc':return c
    return None

def native_domain_v71(reader,b,attr,scale,initial,allowzero):
    typ=reader.block_types(b)
    if attr in PICKUP_ATTRS:
        field='rIpset'; source=typ[0] if len(typ)==1 else None
    elif attr=='Tpset' and cls(b)=='RelToc':
        field='rTp';source=selected_native_curve(b)
    elif attr=='Tset' and cls(b)=='RelIoc':
        field='rTset';source=typ[0] if len(typ)==1 else None
    else:return None
    if source is None:return None
    raw=get(source,field)
    if raw is None:return None
    ru='';proof='';rejected=[];candidates=[]
    try:
        spec=parse_library_range(raw,desc(source,field))
        if spec is None:raise ValueError('Formato nativo no soportado')
        if field=='rIpset':
            # iunit is the setting range unit. imcunit is a different parameter.
            # PF2021 dump: Unidad:p.u.:A sec. (0,1).
            u=get(source,'iunit');ru=scalar_text(source,'iunit',u)
            if normalized_unit(ru) not in ('pu','sec.a','prim.a'):
                raise ValueError('No se pudo demostrar unidad iunit: '+str(u)+' / '+str(ru))
            proof='rIpset + iunit (unidad de ajuste, no imcunit)'
            factor=range_factor(ru,unit(b,attr),scale,'I',b,attr)
        elif field=='rTp':
            ru=unit(b,attr);factor=scale;proof='rTp de pcharac SELECCIONADA; misma variable nativa Tpset'
        else:
            u=get(source,'tmcunit');ru=scalar_text(source,'tmcunit',u)
            # Description may include a section prefix: Tiempo: Unidad:s:ciclos.
            opts=[x.strip() for x in desc(source,'tmcunit').split(':')]
            for ix,label in enumerate(opts):
                if normal(label) in ('UNIDAD','UNIT') and isinstance(u,(int,float)) and u==int(u) and 0<=int(u)<len(opts)-ix-1:
                    ru=opts[ix+1+int(u)];break
            if normalized_unit(ru)!='s':
                # The supplied IOC types all use seconds. No cycle conversion inferred.
                raise ValueError('Unidad de tiempo nativa no soportada: '+str(ru))
            factor=range_factor(ru,unit(b,attr),scale,'T',b,attr)
            proof='rTset + tmcunit (segundos)'
        converted=scale_spec(spec,factor)
        if not valid_spec(converted,allowzero):raise ValueError('Limites nativos invalidos')
        if not spec_contains(converted,initial,True):raise ValueError('Ajuste actual fuera de rango o paso de libreria: '+str(initial))
        candidates.append((converted,key(source),field,value_text(raw),ru,proof))
        return spec_text(converted),candidates,rejected
    except Exception as e:
        rejected.append((key(source),field,value_text(raw),ru,desc(source,field),str(e)))
        return '',candidates,rejected

# Preserve family labels and the existing 4-element setting tuple, while
# carrying immutable per-stage curve limits (not global by manufacturer).
class NativeCurve(str):
    def __new__(cls_,label,signature,imin=1.,imax=math.inf,tmin=0.,factor=1.,adder=0.,tmax=math.inf):
        obj=str.__new__(cls_,label)
        obj.signature=signature;obj.imin=imin;obj.imax=imax;obj.tmin=tmin
        obj.factor=factor;obj.adder=adder;obj.tmax=tmax
        return obj

def native_vector(v):
    if isinstance(v,(tuple,list)):
        return [n for x in v for n in native_vector(x)]
    if isinstance(v,(int,float)) and not isinstance(v,bool):return [float(v)]
    return []

def curve_model_v71(b,family):
    if cls(b)=='RelIoc':
        # In the supplied library cptotime is the configured delay plus a
        # constant starting offset. Reject other native time multipliers.
        ts=number(b,'Tset')
        total=get(b,'cptotime');typ=get(b,'typ_id')
        if total is None or normalized_unit(unit(b,'cptotime'))!='s':
            raise ValueError('No se pudo verificar tiempo total nativo cptotime')
        if normalized_unit(unit(b,'Tset'))!='s':raise ValueError('Tset no expresado en segundos')
        mult=get(typ,'tmultiplier',1.);shift=get(typ,'tshifter',0.)
        if not math.isclose(float(mult),1.) or not math.isclose(float(shift),0.):raise ValueError('Tiempo IOC con escala/desplazamiento no soportado')
        offset=float(total)-ts
        if offset < -1e-7:raise ValueError('Tiempo total IOC incompatible')
        offset=max(0.,offset)
        sig=('IOC',key(typ) if ref_object(typ) else '',round(offset,7),mult,shift)
        return NativeCurve('DT',sig,adder=offset)
    c=selected_native_curve(b)
    if c is None:raise ValueError('No se pudo verificar referencia pcharac para ecuacion y limites')
    it=get(c,'i_type'); vv=native_vector(get(c,'vmat'))
    if family=='DT':
        if it!=0 or len(vv)!=1 or not math.isclose(vv[0],1.,rel_tol=1e-6):raise ValueError('Caracteristica DT nativa no soportada: i_type/vmat')
    elif family in ('IEC SI','IEC VI','IEC EI','IEC LI'):
        # PF characteristic type 1, IEC coefficients from the selected vector.
        # expr is a retained field for other function modes, not the active
        # equation when the selected type is the standard IEC vector.
        k,p,_=CURVES[family]
        if it!=1 or len(vv)!=3 or not all(math.isclose(x,y,rel_tol=1e-6,abs_tol=1e-8) for x,y in zip(vv,(k,p,1.))):
            raise ValueError('Coeficientes i_type/vmat no coinciden con curva IEC: '+str(vv))
    else:
        raise ValueError('Caracteristica nativa no comprobada para el motor V7.2: '+family)
    mi=number(c,'imin');ma=number(c,'imax');tm=number(c,'tmin')
    if not 1<=mi<=ma or tm<0:raise ValueError('Limites de caracteristica invalidos')
    tshift=float(get(b,'Tshift',1.));adder=float(get(b,'Tadder',0.))
    response=float(get(b,'minresptime',0.));lo=float(get(b,'udeftmin',0.));hi=float(get(b,'udeftmax',9999999.))
    # The exported active blocks use neutral modifiers. Do not invent semantics
    # for other configurations; require a native TCC comparison for them.
    if not math.isclose(tshift,1.) or abs(adder)>1e-8 or response>1e-8 or lo>1e-8 or hi<9999998.:raise ValueError('Modificadores TCC no neutros: verificar ecuacion nativa')
    sig=(key(c),it,tuple(vv),mi,ma,tm,tshift,adder,response,lo,hi)
    return NativeCurve(family,sig,mi,ma,tm)

def verify_curve_model(st):
    actual=curve_model_v71(st['block'],str(st['initial'][2]))
    if actual.signature!=st['initial'][2].signature:
        raise ValueError('Caracteristica o limites nativos cambiaron: '+st['label'])
    if cls(st['block'])=='RelToc' and curve_read(st['block'],True)[0]!=str(actual):
        raise ValueError('Familia nativa cambio: '+st['label'])


def native_range(block,attr,scale,initial,allowzero=False):
    return READER.range(block,attr,scale,initial,allowzero)


def validate_domain_specs(block,pa,ta,scale,tscale,ip,td,inv,r):
    out=[]
    for attr,sc,ini,zero,field in ((pa,scale,ip,False,'range_i'),(ta,tscale,td,True,'range_t')):
        if attr=='FIJO':out.append(('list',(ini,)));continue
        native=native_range(block,attr,sc,ini,zero)
        # Auto-populate only from the library; manual ranges remain an explicit fallback.
        raw=r[field] or native
        if not raw:raise ValueError('Rango de libreria no resuelto ('+attr+'); consulte 03_rangos_libreria.csv o confirme un rango real en Detalles')
        spec=read_spec(raw)
        if not valid_spec(spec,zero):raise ValueError('Dominio invalido: '+attr)
        if native and not subset_spec(spec,read_spec(native)):raise ValueError('Rango manual incompatible con limites/pasos de libreria: '+attr)
        r[field]=raw;out.append(spec)
    return tuple(out)


def make_domains(devs,loads,faults,kload,ksens):
    # Restrict pickup by actual load AFTER short-circuit/flow calculations.
    # Enumerate finite domains fully when affordable; otherwise sample valid
    # lattice points, flagging incomplete search (never proof of infeasibility).
    out={}; stats={}
    for k,d in devs.items():
        low=kload*max(loads.get(k,[]) or [0]); ff=[abs(i) for i in faults.get(k,[])]
        anchors=([min(ff)/ksens,max(ff),min(ff)] if ff else [])
        adjustables=sum(not st['fixed'] for st in d['stages'])
        axis_limit=max(3,min(12,int(40000**(1/max(1,2*adjustables)))))
        domains=[];complete=True
        for st in d['stages']:
            initial=st['initial'];ip,td,curve,direction=initial
            if st['fixed']:
                candidates=[initial] if ip+EPS>=low else []
            else:
                si,stt=st['specs']
                ii,ci=select_axis(si,axis_limit,ip,low,anchors)
                tt,ct=select_axis(stt,axis_limit,td,0.,())
                complete=complete and ci and ct
                candidates=sorted(((x,y,curve,direction) for x in ii for y in tt),key=lambda x:(abs(x[0]-ip)/ip+abs(x[1]-td)/max(td,.01),x))
            domains.append(candidates)
        size=math.prod(len(v) for v in domains)
        if size>50000:
            # Many enabled stages: do not build an unbounded Cartesian product.
            complete=False
        product=itertools.islice(itertools.product(*domains),50000)
        out[k]=[x for x in product if all(math.isfinite(trip(x,i/ksens)) for i in faults.get(k,[]))]
        stats[k]=(complete,size,axis_limit,len(out[k]))
    DOMAIN_STATS.clear();DOMAIN_STATS.update(stats)
    return out

DOMAIN_STATS={}


def pickup_scale(block,pa,mode,pri,sec,manual=''):
    if not (pri>0 and sec>0):raise ValueError('TC primario/secundario debe ser positivo')
    pv=number(block,pa); ratio=pri/sec
    u=unit(block,pa).lower().replace(' ','')
    if mode=='A prim':
        if u not in ('a','prim.a','primarya','a(prim)','a(primary)'):raise ValueError('Unidad no compatible con A prim: '+u)
        return 1.0
    if mode=='kA prim':
        if u not in ('ka','prim.ka','ka(prim)'):raise ValueError('Unidad no compatible con kA prim: '+u)
        return 1000.0
    if mode=='A sec':
        if u not in ('a','sec.a','secondarya','a(sec)','a(secondary)'):raise ValueError('Unidad no compatible con A sec: '+u)
        return ratio
    if mode=='pu via Ipsetr':
        if u not in ('p.u.','pu','p.u','-',''):raise ValueError('Unidad no compatible con p.u.: '+u)
        if pa=='Ipsetr' or pv<=0:raise ValueError('No hay base p.u. verificable')
        if unit(block,'Ipsetr').lower().replace(' ','') not in ('sec.a','secondarya','a(sec)','a(secondary)'):raise ValueError('Ipsetr no esta identificado como A secundarios')
        return number(block,'Ipsetr')/pv*ratio
    if mode=='Factor manual':return float(manual)
    raise ValueError('Seleccione base de corriente real')

def pickup_mode(block,pa):
    u=unit(block,pa).lower().replace(' ','')
    if u in ('prim.a','primarya','a(prim)','a(primary)'):return 'A prim'
    if u in ('prim.ka','ka(prim)'):return 'kA prim'
    if u in ('sec.a','secondarya','a(sec)','a(secondary)'):return 'A sec'
    if u in ('p.u.','pu','p.u') and 'Ipsetr' in nums(block,['Ipsetr']):return 'pu via Ipsetr'
    return ''

def time_scale(block,ta,inv):
    if ta=='FIJO':
        if inv:raise ValueError('Curva inversa requiere multiplicador')
        return 1.
    u=unit(block,ta).lower().replace(' ','')
    if inv:
        if u not in ('','-','p.u.','pu','p.u','1','%'):raise ValueError('Unidad de multiplicador no reconocida: '+u)
        return .01 if u=='%' else 1.
    if u in ('s','sec','seconds'):return 1.
    if u=='ms':return .001
    raise ValueError('Unidad de retardo no reconocida: '+u)

def stage_from_row(relay,block,locked,r,cts):
    status=r['status']; ansi=r['ansi']; label=name(relay)+' / '+name(block)
    if get(block,'outserv')==1:
        if status=='SI':raise ValueError('Bloque fuera de servicio; no se habilitara')
        return None,'FUERA_SERVICIO'
    if ansi=='OTRA':return None,'AUXILIAR_O_FUERA_ALCANCE_NO_AJUSTADA'
    if status=='NO':return None,'DESHABILITADA VALIDADA'
    if status!='SI' or ansi not in ('50','51','50N','51N'):raise ValueError('Valide estado y ANSI')
    if not owns(relay,block) or get(relay,'outserv')!=0 or get(block,'outserv')!=0:raise ValueError('Instancia/estado no verificado')
    inv=ansi in ('51','51N'); ch='N' if ansi.endswith('N') else 'F'
    if inv!=(cls(block)=='RelToc'):raise ValueError('ANSI no coincide con clase de bloque; revise modelo')
    prefix,flag=r['flag'].split('.',1); fobj=block if prefix=='B' else relay if prefix=='R' else None
    if fobj is None or flag not in FLAG_ATTRS and (not flag or ':' in flag):raise ValueError('Bandera invalida')
    if fobj is relay and flag=='outserv':raise ValueError('outserv del rele no valida etapa')
    if flag=='outserv' and get(fobj,flag)!=0:raise ValueError('Bandera outserv no habilitada')
    fv=number(fobj,flag)
    pa,ta=r['pa'],r['ta']
    if pa not in PICKUP_ATTRS or (ta!='FIJO' and ta not in TIME_ATTRS) or pa==ta or flag in (pa,ta):raise ValueError('Atributos invalidos')
    # Ipsetr is a derived/display value in many libraries: use native Ipset if available.
    if pa=='Ipsetr' and 'Ipset' in nums(block,['Ipset']) and not locked and r['adjust']=='SI':raise ValueError('Use Ipset para escritura; Ipsetr puede ser derivado')
    pv=number(block,pa); tv=0. if ta=='FIJO' else number(block,ta)
    if r['ct'] not in cts and r['ct'] not in ('Manual (TC verificado)','Sin TC / medida directa verificada'):raise ValueError('Seleccione TC de medida o documente medida directa')
    ct=cts.get(r['ct']); pri,sec=float(r['pri']),float(r['sec'])
    if r['ct']=='Sin TC / medida directa verificada' and (pri!=1 or sec!=1):raise ValueError('Medida directa requiere base 1/1 confirmada; de otro modo seleccione TC manual')
    if not all(math.isfinite(x) and x>0 for x in (pri,sec)):raise ValueError('TC no confirmado')
    taps=ct_taps(ct)
    if ct is not None and taps[0] is not None and (not math.isclose(taps[0],pri) or not math.isclose(taps[1],sec)):raise ValueError('TC elegido no coincide con sus tomas reales; revise o seleccione TC manual documentado')
    scale=pickup_scale(block,pa,r['base'],pri,sec,r['factor']);tscale=time_scale(block,ta,inv)
    ip,td=pv*scale,tv*tscale
    direct=native_primary_read(block)
    if direct and any(not math.isclose(v,ip,rel_tol=1e-5,abs_tol=1e-4) for _,v in direct):raise ValueError('Pickup primario nativo no coincide con conversion TC: '+str(direct))
    if not all(math.isfinite(x) for x in (ip,td,scale)) or ip<=0 or scale<=0 or td<0:raise ValueError('Ajustes/escala invalidos')
    curve=r['curve'] if inv else 'DT'
    detected=suggested_curve(block) if inv else 'DT'
    if detected and curve!=detected:raise ValueError('Familia elegida no coincide con caracteristica nativa detectada: '+detected)
    if curve not in (tuple(CURVES)+('DT',) if inv else ('DT',)):raise ValueError('Curva no resuelta: revise referencia nativa en 03_curvas_detectadas.csv y Detalles (no se cambia familia)')
    if get(block,'idir',0)!=0:raise ValueError('Etapa direccional fuera del alcance no direccional')
    curve=curve_model_v71(block,curve)
    # Use the reported effective stage ratio as an independent channel check.
    ratio=str(get(block,'ctratio',''))
    match=re.fullmatch(r'\s*('+NUMPAT+r')\s*A?\s*/\s*('+NUMPAT+r')\s*A?\s*',ratio,re.I)
    if match and (not math.isclose(float(match[1]),pri,rel_tol=1e-6) or not math.isclose(float(match[2]),sec,rel_tol=1e-6)):
        raise ValueError('Relacion efectiva ctratio no coincide con TC elegido: '+ratio)
    direction=0 # alcance confirmado: sobrecorriente no direccional
    if r['direction']!='Ambos':raise ValueError('Esta version estudia solo funciones no direccionales')
    initial=(ip,td,curve,direction); fixed=locked or r['adjust']=='NO'
    if r['adjust'] not in ('SI','NO'):raise ValueError('Confirme si es ajustable')
    specs=None
    if not fixed:
        specs=validate_domain_specs(block,pa,ta,scale,tscale,ip,td,inv,r)
    st=dict(relay=relay,block=block,label=label,ansi=ansi,ch=ch,flagobj=fobj,flag=flag,flagval=fv,pa=pa,ta=ta,pv=pv,tv=tv,scale=scale,tscale=tscale,initial=initial,specs=specs,fixed=fixed,ct=ct,ct_name=name(ct) if ct else r['ct'],ct_pri=pri,ct_sec=sec,ct_taps=taps,base=r['base'],native_unit=unit(block,pa))
    if not flag_ok(st):raise ValueError('Etapa no habilitada')
    return st,'HABILITADA'

ANSI_ORDER=('51','50','51N','50N')
NONE_STAGE='— Mantener ajustes —'

def ct_map(relay):
    return {('%d: '%(i+1))+name(ct):ct for i,ct in enumerate(ct_candidates(relay))}

def default_row(relay,b,locked,cts):
    ansi=suggested_ansi(b); inv=cls(b)=='RelToc'
    ps=nums(b,PICKUP_ATTRS);ts=nums(b,TIME_ATTRS)
    pa=ps[0] if ps else '';ta=('Tpset' if inv and 'Tpset' in ts else 'Tset' if not inv and 'Tset' in ts else ts[0] if ts else '')
    ctsel=next(iter(cts)) if len(cts)==1 else '';p,sec=ct_taps(cts.get(ctsel))
    r=dict(status='NO' if get(b,'outserv')==1 else 'SI' if get(b,'outserv')==0 else '',ansi=ansi,ct=ctsel,pri=precise(p),sec=precise(sec),pa=pa,base=pickup_mode(b,pa),factor='',ta=ta,curve=suggested_curve(b) if inv else 'DT',direction='Ambos',adjust='NO',range_i='',range_t='',flag='B.outserv' if get(b,'outserv') is not None else '',ip='',td='')
    if r['status']=='SI' and r['ansi'] in ANSI_ORDER:
        try:
            sc=pickup_scale(b,pa,r['base'],float(p),float(sec)); tc=time_scale(b,ta,inv)
            r['range_i']=native_range(b,pa,sc,number(b,pa)*sc)
            r['range_t']=native_range(b,ta,tc,number(b,ta)*tc,True)
        except Exception:pass
    return r

def preview_row(b,r):
    try:
        sc=pickup_scale(b,r['pa'],r['base'],float(r['pri']),float(r['sec']),r['factor']);v=number(b,r['pa'])*sc
        native=native_primary_read(b)
        ip=fmt(v) if math.isfinite(v) and v>0 and all(math.isclose(q,v,rel_tol=1e-5,abs_tol=1e-4) for _,q in native) else 'REVISAR'
    except Exception:ip='REVISAR'
    try:
        ta=r['ta'];td='0' if ta=='FIJO' else fmt(number(b,ta)*time_scale(b,ta,cls(b)=='RelToc')) or 'REVISAR'
    except Exception:td='REVISAR'
    return ip,td

def eligible_stage(b,r,ansi):
    return get(b,'outserv')==0 and r['status']=='SI' and r['ansi']==ansi and ((cls(b)=='RelToc')==(ansi in ('51','51N')))

def selected_rows(relay,blocks,rows,selected,locked,cts):
    # Every enabled stage is still evaluated. Only explicitly selected stages may change.
    selected_ids={x for x in selected.values() if x is not None}
    if len(selected_ids)!=sum(x is not None for x in selected.values()):raise ValueError('Una etapa no puede seleccionarse dos veces')
    for ansi,k in selected.items():
        if k is not None and not any(key(b)==k and eligible_stage(b,rows[k],ansi) for b in blocks):raise ValueError('Seleccion no habilitada o incompatible: '+ansi)
    out=[];errors=[]
    for b in blocks:
        r=dict(rows[key(b)]);r['adjust']='SI' if not locked and key(b) in selected_ids else 'NO';r['ip'],r['td']=preview_row(b,r)
        try:
            st,status=stage_from_row(relay,b,locked,r,cts)
            if st is not None:st['selected']=key(b) in selected_ids
            out.append((b,st,status,r))
        except Exception as e:errors.append(name(b)+': '+str(e))
    if errors:raise ValueError('\n'.join(errors))
    if not any(st for b,st,status,r in out):raise ValueError('No hay etapas habilitadas de sobrecorriente verificadas')
    return out

def fit_dialog(win, width=1500, height=760):
    # Tk reports logical screen units; leave margins for Windows taskbar/title.
    sw,sh=win.winfo_screenwidth(),win.winfo_screenheight()
    w=max(320,min(width,sw-70));h=max(240,min(height,sh-120))
    win.geometry('%dx%d+%d+%d'%(w,h,max(0,(sw-w)//2),max(0,(sh-h)//2-25)))
    win.minsize(min(w,620),min(h,350))
    return max(280,w-30)

def relay_table(ui,relay,blocks,locked,raw_input=None,selected_ids=None):
    from tkinter import ttk
    tk=ui.tk; win=tk.Toplevel(ui.root);win.title('Validacion 6 - '+name(relay));wrap=fit_dialog(win,1450,760);win.attributes('-topmost',True)
    tk.Label(win,text=name(relay)+(' | BLOQUEADO' if locked else ' | Ajustable'),font=('Arial',14,'bold')).pack(anchor='w',padx=10,pady=6)
    msg=('Confirme todas las etapas del grupo ACTIVO, TC real (tomas y medida), curva y sentido respecto a la rama. '
         'SI/NO indica participacion real en disparo; outserv=0 solo es candidato. Los bloques fuera de servicio no se modifican. '
         'Desplace horizontalmente para editar mapeo/rangos. No se escriben datos en esta ventana. Rango: min,max,paso o lista:v1,v2,... o continuo:min,max; A primarios y TMS/TDS o s. '
         'Rangos iniciales vacios: ingrese limites reales si autoriza ajuste. Para mantener una etapa, marque Ajustar=NO.')
    if raw_input is not None:msg='Corrija solo los datos pendientes. Rangos: minimo,maximo,paso o lista:v1,v2,... o continuo:min,max. Se leen de la libreria cuando sea posible. La autorizacion de ajuste se decide en la planilla general, no aqui. No se escribe en el modelo.'
    tk.Label(win,text=msg,wraplength=wrap,justify='left').pack(anchor='w',padx=10)
    cts=ct_map(relay)
    ctlabels=list(cts)+['Manual (TC verificado)','Sin TC / medida directa verificada']
    tk.Label(win,text='TC candidatos: '+(' | '.join(k+' '+str(ct_taps(v)) for k,v in cts.items()) or 'Ninguno leido; confirmar manualmente. Para medida directa, indicar 1/1 si corresponde.'),wraplength=wrap,justify='left').pack(anchor='w',padx=10,pady=4)
    foot=ttk.Frame(win);foot.pack(fill='x',padx=8,pady=4)
    confirm=tk.BooleanVar(value=False)
    if raw_input is None:ttk.Checkbutton(win,text='Confirmo datos tecnicos verificados.',variable=confirm).pack(anchor='w',padx=10)
    area=tk.Frame(win);area.pack(fill='both',expand=True,padx=8)
    canvas=tk.Canvas(area);canvas.grid(row=0,column=0,sticky='nsew'); area.rowconfigure(0,weight=1);area.columnconfigure(0,weight=1)
    y=ttk.Scrollbar(area,orient='vertical',command=canvas.yview);y.grid(row=0,column=1,sticky='ns');x=ttk.Scrollbar(area,orient='horizontal',command=canvas.xview);x.grid(row=1,column=0,sticky='ew');canvas.configure(yscrollcommand=y.set,xscrollcommand=x.set)
    frame=ttk.Frame(canvas);canvas.create_window((0,0),window=frame,anchor='nw');frame.bind('<Configure>',lambda e:canvas.configure(scrollregion=canvas.bbox('all')))
    headers=['Etapa / clase','Estado objeto','Activa?','ANSI','TC de medida','TC prim A','TC sec A','Pickup A prim','Tiempo / TMS','Curva','Sentido','Ajustar?','Rango pickup','Rango tiempo','Bandera B/R','Atributo I','Base I','Factor manual','Atributo t','Datos nativos']
    for i,h in enumerate(headers):ttk.Label(frame,text=h,font=('Arial',9,'bold')).grid(row=0,column=i,padx=4,pady=6,sticky='w')
    rows=[]; result=[]; accepted=[False]
    def make_var(val=''):return tk.StringVar(value=val)
    for ix,b in enumerate(blocks,1):
        inv=cls(b)=='RelToc'; ps=nums(b,PICKUP_ATTRS);ts=nums(b,TIME_ATTRS)
        defaults=default_row(relay,b,locked,cts)
        if raw_input is not None:defaults.update(raw_input[key(b)])
        if selected_ids is not None:defaults['adjust']='SI' if not locked and key(b) in selected_ids else 'NO'
        r={k:make_var(v) for k,v in defaults.items()}
        rows.append((b,r))
        def labelcell(col,text):ttk.Label(frame,text=text).grid(row=ix,column=col,sticky='w',padx=4,pady=3)
        def cell(col,k,w,choices=None,readonly=False):
            if choices is not None:widget=ttk.Combobox(frame,textvariable=r[k],values=choices,width=w,state='readonly' if readonly else 'normal')
            else:widget=ttk.Entry(frame,textvariable=r[k],width=w,state='readonly' if readonly else 'normal')
            widget.grid(row=ix,column=col,padx=3,pady=3,sticky='w');return widget
        labelcell(0,name(b)+' / '+cls(b));labelcell(1,state(b));cell(2,'status',5,['SI','NO'],True);cell(3,'ansi',7,['50','51','50N','51N','OTRA'],True)
        cell(4,'ct',23,ctlabels,True);cell(5,'pri',9);cell(6,'sec',8);cell(7,'ip',13,readonly=True);cell(8,'td',12,readonly=True)
        cell(9,'curve',12,['DT']+list(CURVES),True);cell(10,'direction',12,['Ambos'],True);adjust_cell=cell(11,'adjust',6,['SI','NO'],True)
        if raw_input is not None:adjust_cell.configure(state='disabled')
        cell(12,'range_i',19);cell(13,'range_t',19);cell(14,'flag',18,['B.'+a for a in nums(b,FLAG_ATTRS)]+['R.'+a for a in nums(relay,FLAG_ATTRS) if a!='outserv']);cell(15,'pa',12,ps,True);cell(16,'base',16,['A prim','kA prim','A sec','pu via Ipsetr','Factor manual'],True);cell(17,'factor',12);cell(18,'ta',12,ts+(['FIJO'] if not inv else []),True)
        labelcell(19,attr_hint(b,ps+ts)+' | Curva: '+str(curve_read(b)[1]) if inv else attr_hint(b,ps+ts))
        def update(*args,b=b,r=r):
            try:
                pa=r['pa'].get();sc=pickup_scale(b,pa,r['base'].get(),float(r['pri'].get()),float(r['sec'].get()),r['factor'].get());r['ip'].set(fmt(number(b,pa)*sc))
            except Exception:r['ip'].set('REVISAR')
            try:
                ta=r['ta'].get();r['td'].set('0' if ta=='FIJO' else fmt(number(b,ta)*time_scale(b,ta,cls(b)=='RelToc')))
            except Exception:r['td'].set('REVISAR')
        def ctchange(*args,r=r):
            p,s=ct_taps(cts.get(r['ct'].get()));r['pri'].set(precise(p));r['sec'].set(precise(s))
        def pachange(*args,b=b,r=r):r['base'].set(pickup_mode(b,r['pa'].get()))
        r['ct'].trace_add('write',ctchange);r['pa'].trace_add('write',pachange)
        for k in ('pa','base','pri','sec','factor','ta'):r[k].trace_add('write',update)
        update()
    def set_fixed():
        for b,r in rows:r['adjust'].set('NO')
    def fill_current():
        for b,r in rows:
            try:
                i=precise(number(b,r['pa'].get())*pickup_scale(b,r['pa'].get(),r['base'].get(),float(r['pri'].get()),float(r['sec'].get()),r['factor'].get()))
                ta=r['ta'].get();t='0' if ta=='FIJO' else precise(number(b,ta)*time_scale(b,ta,cls(b)=='RelToc'))
                if i:r['range_i'].set(i+','+i+',1')
                if t:r['range_t'].set(t+','+t+',0.01')
            except Exception:continue
    if raw_input is None:ttk.Button(foot,text='Mantener todos los ajustes',command=set_fixed).pack(side='left',padx=4)
    ttk.Button(foot,text='Copiar valores actuales a rangos (sin variacion)',command=fill_current).pack(side='left',padx=4)
    def accept():
        if raw_input is not None:
            result.extend((b,{k:v.get().strip() for k,v in r.items()}) for b,r in rows);accepted[0]=True;win.destroy();return
        if not confirm.get():ui.mb.showwarning('Validacion','Confirme la revision tecnica de la tabla.',parent=win);return
        temp=[];errors=[]
        for b,r in rows:
            raw={k:v.get().strip() for k,v in r.items()}
            try:st,status=stage_from_row(relay,b,locked,raw,cts);temp.append((b,st,status,raw))
            except Exception as e:errors.append(name(b)+': '+str(e))
        if errors:ui.mb.showerror('Revise estas etapas','\n'.join(errors),parent=win);return
        if not any(st for b,st,status,raw in temp):ui.mb.showerror('Validacion','No hay etapas habilitadas de sobrecorriente verificadas.',parent=win);return
        result.extend(temp);accepted[0]=True;win.destroy()
    ttk.Button(foot,text='Guardar detalles' if raw_input is not None else 'Confirmar tabla y continuar',command=accept).pack(side='right',padx=4)
    ttk.Button(foot,text='Cancelar',command=win.destroy).pack(side='right',padx=4)
    win.grab_set();ui.root.wait_window(win)
    if not accepted[0]:raise Cancel()
    return result

def general_table(ui,mapped,locked_ids,folder):
    """One matrix, two rows per relay. No model writes in this window."""
    from tkinter import ttk
    tk=ui.tk;win=tk.Toplevel(ui.root);win.title('Validacion 6 - Planilla general de ajustes');wrap=fit_dialog(win);win.attributes('-topmost',True)
    ttk.Label(win,text='Planilla general de ajustes iniciales',font=('Arial',15,'bold')).pack(anchor='w',padx=12,pady=8)
    ttk.Label(win,text='Seleccione las funciones a ajustar en cada equipo. Los valores se leen de la funcion elegida (A primarios). Las otras etapas activas se verifican con ajustes fijos.\nAmarillo = dato pendiente. Pulse una curva amarilla para confirmar su familia real. Detalles: otros datos. Rangos de libreria: consulte Opciones avanzadas. Verifique unidades inferidas y logicas auxiliares antes de confirmar.',justify='left',wraplength=wrap).pack(anchor='w',padx=12)
    foot=ttk.Frame(win);foot.pack(fill='x',padx=10,pady=5)
    review=tk.BooleanVar(value=False)
    ttk.Checkbutton(win,text='Confirmo grupo activo, logica de disparo, TC, curvas, unidades/rangos de libreria (incluidas inferidas) y alcance no direccional.',variable=review).pack(anchor='w',padx=12,pady=3)
    area=ttk.Frame(win);area.pack(fill='both',expand=True,padx=8,pady=6);area.rowconfigure(0,weight=1);area.columnconfigure(0,weight=1)
    can=tk.Canvas(area);can.grid(row=0,column=0,sticky='nsew');sy=ttk.Scrollbar(area,orient='vertical',command=can.yview);sy.grid(row=0,column=1,sticky='ns');sx=ttk.Scrollbar(area,orient='horizontal',command=can.xview);sx.grid(row=1,column=0,sticky='ew');can.configure(yscrollcommand=sy.set,xscrollcommand=sx.set)
    frame=tk.Frame(can);can.create_window((0,0),window=frame,anchor='nw');frame.bind('<Configure>',lambda e:can.configure(scrollregion=can.bbox('all')))
    headers=['Rele / reconectador','TC (A/A)','I> 51 (A)','Curva','Dial / s','I>> 50 (A)','t>> (s)','I0> 51N (A)','Curva','Dial / s','I0>> 50N (A)','t0>> (s)','Revision']
    for j,h in enumerate(headers):tk.Label(frame,text=h,bg='#91cc54',fg='#172510',font=('Arial',9,'bold'),padx=5,pady=6).grid(row=0,column=j,sticky='nsew',padx=1)
    records=[];result={};confirmed=[False]
    def error_for(rec):
        try:return selected_rows(rec['relay'],rec['blocks'],rec['rows'],rec['selected'],rec['locked'],rec['cts']),''
        except Exception as e:return None,str(e)
    def label_for(b):return name(b)+' ['+cls(b)+']'
    def options(rec,ansi):
        out={NONE_STAGE:None}
        for b in rec['blocks']:
            k=key(b)
            if eligible_stage(b,rec['rows'][k],ansi):
                label=label_for(b)
                if label in out:label+=' | '+k
                out[label]=k
        return out
    def confirm_curve(rec,a):
        k=rec['selected'].get(a)
        if k is None:k=next((v for v in rec['options'][a].values() if v is not None),None)
        if k is None:return
        b=rec['objects'][k];r=rec['rows'][k]
        family,evidence=curve_read(b,True)
        if family:
            r['curve']=family;refresh(rec);return
        labels=['DT']+list(CURVES)
        w=tk.Toplevel(win);w.title('Confirmar curva configurada - '+name(b));w.transient(win);fit_dialog(w,850,480)
        ttk.Label(w,text=name(rec['relay'])+' / '+name(b),font=('Arial',11,'bold')).pack(anchor='w',padx=10,pady=6)
        ttk.Label(w,text='No se identifico la familia con certeza. Consulte la curva REAL en PowerFactory. Esta seleccion no cambia la curva del modelo.',wraplength=760,justify='left').pack(anchor='w',padx=10)
        v=tk.StringVar(value=r['curve']);ttk.Combobox(w,textvariable=v,values=labels,state='readonly',width=25).pack(anchor='w',padx=10,pady=8)
        def save():
            if v.get() not in labels:return
            if not ui.mb.askyesno('Validar curva','Confirma que '+v.get()+' es la curva real configurada en esta etapa? No se cambiara la familia.',parent=w,default='no'):return
            r['curve']=v.get();review.set(False);w.destroy();refresh(rec)
        f=ttk.Frame(w);f.pack(fill='x',padx=10,pady=4)
        ttk.Button(f,text='Confirmar curva real',command=save).pack(side='right');ttk.Button(f,text='Cancelar',command=w.destroy).pack(side='right',padx=5)
        txt=tk.Text(w,wrap='word',height=8);txt.pack(fill='both',expand=True,padx=10,pady=6)
        txt.insert('1.0','Evidencia nativa de seleccion:\n'+('\n'.join(str(x) for x in evidence) or 'Sin etiqueta concluyente. Consulte los atributos exportados.'));txt.config(state='disabled')
        w.grab_set();win.wait_window(w);win.grab_set();win.lift()
    def refresh(rec,rebuild=False):
        if rebuild:
            for a,cb in rec['combos'].items():
                opts=options(rec,a);rec['options'][a]=opts;cb.configure(values=list(opts))
                old=rec['selected'].get(a)
                label=next((l for l,k in opts.items() if k==old),NONE_STAGE)
                rec['selected'][a]=opts[label];rec['vars'][a].set(label)
        tc_labels=set()
        for a in ANSI_ORDER:
            k=rec['selected'][a];cells=rec['cells'][a]
            # No selection means no displayed stage; all enabled stages still enter validation.
            show=k if k is not None else next((v for v in rec['options'][a].values() if v is not None),None)
            if show is None:vals=['—']*len(cells)
            else:
                b=rec['objects'][show];r=rec['rows'][show];ip,td=preview_row(b,r);r['ip'],r['td']=ip,td
                vals=[ip,r['curve'] or 'REVISAR',td] if len(cells)==3 else [ip,td]
                tc_labels.add((r['pri']+'/'+r['sec']) if r['pri'] and r['sec'] else 'REVISAR')
            for lab,value in zip(cells,vals):lab.configure(text=value,bg='#fff1a8' if value=='REVISAR' else '#f3f6f1' if k is None or rec['locked'] else 'white')
            if len(cells)==3:
                cells[1].configure(cursor='hand2' if show is not None and not r['curve'] else 'arrow')
                cells[1].unbind('<Button-1>')
                if show is not None and not r['curve']:cells[1].bind('<Button-1>',lambda e,rec=rec,a=a:confirm_curve(rec,a))
        for b in rec['blocks']:
            r=rec['rows'][key(b)]
            if r['status']=='SI' and r['ansi']!='OTRA':tc_labels.add(r['pri']+'/'+r['sec'] if r['pri'] and r['sec'] else 'REVISAR')
        rec['tc'].configure(text=' | '.join(sorted(tc_labels)) or '—',bg='#fff1a8' if 'REVISAR' in tc_labels else 'white')
        _,err=error_for(rec);rec['error']=err
        rec['status'].configure(text='Revisar' if err else 'OK',bg='#fff1a8' if err else '#e2f1da')
    def change(rec,a):
        rec['selected'][a]=rec['options'][a].get(rec['vars'][a].get());review.set(False);refresh(rec)
    def details(rec):
        try:
            raw=relay_table(ui,rec['relay'],rec['blocks'],rec['locked'],rec['rows'],{k for k in rec['selected'].values() if k})
            rec['rows']={key(b):r for b,r in raw};review.set(False);refresh(rec,True)
        except Cancel:pass
        finally:
            if win.winfo_exists():win.grab_set();win.lift()
    def show_issues():
        lines=[]
        for rec in records:
            refresh(rec)
            if rec['error']:lines.append(name(rec['relay'])+'\n'+rec['error'])
        show_text(ui,'Datos pendientes de validacion','\n\n'.join(lines) if lines else 'No hay datos pendientes. Confirme la revision tecnica global.')
        if win.winfo_exists():win.grab_set();win.lift()
    for idx,(relay,br,side,blocks) in enumerate(mapped):
        if not blocks:raise ValueError('Rele sin bloques accesibles: '+key(relay))
        locked=key(relay) in locked_ids;cts=ct_map(relay);rows={key(b):default_row(relay,b,locked,cts) for b in blocks}
        rec=dict(relay=relay,blocks=blocks,locked=locked,cts=cts,rows=rows,objects={key(b):b for b in blocks},selected={},options={},vars={},combos={},cells={})
        records.append(rec);r0=1+2*idx;r1=r0+1;typ=get(relay,'typ_id');model_label=name(typ) if typ is not None else 'ElmRelay'
        tk.Label(frame,text='Funcion seleccionada'+(' | BLOQUEADO' if locked else ''),fg='#4b5a60',anchor='w',padx=4).grid(row=r0,column=0,sticky='w')
        tk.Label(frame,text=name(relay)+'\n'+model_label,anchor='w',justify='left',font=('Arial',9,'bold'),padx=4).grid(row=r1,column=0,sticky='w',pady=(0,8))
        rec['tc']=tk.Label(frame,text='',padx=4);rec['tc'].grid(row=r1,column=1,sticky='nsew',padx=1,pady=(0,8))
        for a,col,width in zip(ANSI_ORDER,(2,5,7,10),(3,2,3,2)):
            opts=options(rec,a);rec['options'][a]=opts
            first=next((l for l,k in opts.items() if k is not None),NONE_STAGE)
            # Locked relays retain display selection, not write authorization.
            rec['selected'][a]=opts[first];var=tk.StringVar(value=first);rec['vars'][a]=var
            cb=ttk.Combobox(frame,textvariable=var,values=list(opts),state='disabled' if locked else 'readonly',width=20 if width==3 else 15);cb.grid(row=r0,column=col,columnspan=width,sticky='ew',padx=2,pady=2);rec['combos'][a]=cb;cb.bind('<<ComboboxSelected>>',lambda e,rec=rec,a=a:change(rec,a))
            rec['cells'][a]=[]
            for j in range(width):
                lab=tk.Label(frame,width=10 if width==3 and j==1 else 9,relief='groove',bd=1,padx=2);lab.grid(row=r1,column=col+j,sticky='nsew',padx=1,pady=(0,8));rec['cells'][a].append(lab)
        ttk.Button(frame,text='Detalles',command=lambda rec=rec:details(rec)).grid(row=r0,column=12,padx=4);rec['status']=tk.Label(frame,text='');rec['status'].grid(row=r1,column=12,sticky='nsew',padx=4,pady=(0,8));refresh(rec)
    def fixed_all():
        for rec in records:
            if rec['locked']:continue
            for a in ANSI_ORDER:rec['selected'][a]=None;rec['vars'][a].set(NONE_STAGE)
            refresh(rec)
        review.set(False)
    def batch_ranges():
        w=tk.Toplevel(win);w.title('Rangos comunes verificados');w.transient(win);w.attributes('-topmost',True)
        ttk.Label(w,text='Opcional: aplique rangos comunes solo si son admitidos por TODOS los equipos afectados.\nSolo se rellenan rangos vacios de etapas seleccionadas y no bloqueadas. Min,max,paso.',justify='left').grid(row=0,column=0,columnspan=3,padx=10,pady=8)
        ttk.Label(w,text='ANSI').grid(row=1,column=0);ttk.Label(w,text='Pickup (A prim)').grid(row=1,column=1);ttk.Label(w,text='Dial o segundos').grid(row=1,column=2)
        vv={}
        for i,a in enumerate(ANSI_ORDER,2):
            ttk.Label(w,text=a).grid(row=i,column=0,padx=8,pady=4);v1=tk.StringVar();v2=tk.StringVar();vv[a]=(v1,v2);ttk.Entry(w,textvariable=v1,width=25).grid(row=i,column=1,padx=5);ttk.Entry(w,textvariable=v2,width=25).grid(row=i,column=2,padx=5)
        def apply():
            try:
                vals={a:(i.get().strip(),t.get().strip()) for a,(i,t) in vv.items()}
                for a,(i,t) in vals.items():
                    for x,is_time in ((i,False),(t,True)):
                        if not x:continue
                        lo,hi,step=map(float,x.split(','))
                        if not all(math.isfinite(z) for z in (lo,hi,step)) or not (0<=lo<=hi and step>0) or (lo==0 and (not is_time or a in ('51','51N'))):raise ValueError('Rango invalido: '+a)
                if not ui.mb.askyesno('Confirmar rangos','Confirma que los rangos son compatibles con todos los equipos seleccionados a los que se aplicaran?',parent=w,default='no'):return
                for rec in records:
                    if rec['locked']:continue
                    for a,k in rec['selected'].items():
                        if k is None:continue
                        r=rec['rows'][k]
                        for field,value in zip(('range_i','range_t'),vals[a]):
                            if value and not r[field]:r[field]=value
                    refresh(rec)
                review.set(False);w.destroy()
            except Exception as e:ui.mb.showerror('Rango',str(e),parent=w)
        ttk.Button(w,text='Aplicar rangos confirmados',command=apply).grid(row=6,column=1,pady=8);ttk.Button(w,text='Cancelar',command=w.destroy).grid(row=6,column=2,pady=8)
        w.grab_set();win.wait_window(w);win.grab_set();win.lift()
    def pilot_ranges():
        """One optional batch for missing domains; engineering hypotheses only."""
        message=('Se propondran rejillas de PRUEBA a partir de los ajustes iniciales: '
                 'pickup 75 a 125% en 3 puntos, dial 50 a 150% en 3 puntos y '
                 'retardo 50 a 150% (si es cero, 0/0.05/0.10 s). No son limites de fabricante.\n\n'
                 'Solo acepte si ha comprobado que los valores y sus pasos son admitidos por cada equipo. '
                 'Puede corregirlos en Detalles. Los rangos nativos ya encontrados no se sustituyen. '
                 'Los bloqueados y las etapas no seleccionadas no se modifican. ¿Usar propuesta de prueba?')
        if not ui.mb.askyesno('Rangos preliminares - requieren verificacion',message,parent=win,default='no'):return
        for rec in records:
            if rec['locked']:continue
            for a,k in rec['selected'].items():
                if k is None:continue
                b=rec['objects'][k];r=rec['rows'][k]
                try:
                    ip=number(b,r['pa'])*pickup_scale(b,r['pa'],r['base'],float(r['pri']),float(r['sec']),r['factor'])
                    td=0 if r['ta']=='FIJO' else number(b,r['ta'])*time_scale(b,r['ta'],cls(b)=='RelToc')
                    if ip<=0 or td<0:continue
                    if not r['range_i']:r['range_i']=','.join(precise(x) for x in (.75*ip,1.25*ip,.25*ip))
                    if not r['range_t'] and r['ta']!='FIJO':
                        r['range_t']=','.join(precise(x) for x in ((.5*td,1.5*td,.5*td) if td>0 else (0,.1,.05)))
                except Exception:continue
            refresh(rec)
        review.set(False)
    def raw_diagnostic():
        rows=[];curve_rows=[];range_rows=[];normalized=[]
        for rec in records:
            relay=rec['relay']; seen=set()
            pending=[(relay,'RELE'),(probe(relay,'typ_id'),'TIPO_RELE')]
            pending += [(ct,'TC') for ct in rec['cts'].values()]
            pending += [(probe(ct,'typ_id'),'TIPO_TC') for ct in rec['cts'].values()]
            for b in rec['blocks']:
                pending.extend(READER.audit_objects(b))
                r=rec['rows'][key(b)]; fam,ev=curve_read(b) if cls(b)=='RelToc' else ('DT',[])
                curve_rows.append((name(relay),name(b),state(b),fam or 'NO_RESUELTA',str(ev)))
                normalized.append((name(relay),name(b),cls(b),state(b),r['ansi'],r['ct'],r['pri'],r['sec'],r['ip'],r['td'],r['curve'],r['range_i'],r['range_t'],r['pa'],r['ta'],r['base']))
                for (bid,attr,sc,zero),(result,candidates,rejected) in list(READER.range_evidence.items()):
                    if bid!=key(b):continue
                    for spec,source,field,raw,ru,proof in candidates:
                        range_rows.append((name(relay),name(b),attr,result or 'AMBIGUO',source,field,raw,ru,proof,spec_text(spec),'CANDIDATO'))
                    for source,field,raw,ru,dd,reason in rejected:
                        range_rows.append((name(relay),name(b),attr,result or 'NO_RESUELTO',source,field,raw,ru,dd,'',reason))
                    if not candidates and not rejected:range_rows.append((name(relay),name(b),attr,'NO_RESUELTO','','','','','','','SIN ATRIBUTO DE RANGO ACCESIBLE'))
            for o,role in pending:
                if not ref_object(o) or key(o) in seen:continue
                seen.add(key(o))
                for a,(v,u,d) in READER.fields(o).items():
                    rows.append((name(relay),role,key(o),cls(o),a,value_text(v),u,d))
        write_csv(folder,'03_atributos_nativos_V72.csv',['Rele','Origen','Objeto','Clase','Atributo','Valor','Unidad','Descripcion'],rows)
        write_csv(folder,'03_curvas_detectadas.csv',['Rele','Etapa','Estado','Familia interpretada','Evidencia de seleccion'],curve_rows)
        write_csv(folder,'03_rangos_libreria.csv',['Rele','Etapa','Parametro','Dominio seleccionado (A prim o dial/s)','Objeto','Atributo','Valor nativo','Unidad','Evidencia','Dominio convertido','Estado'],range_rows)
        write_csv(folder,'03_base_normalizada.csv',['Rele','Etapa','Clase','Estado','ANSI','TC','TC prim A','TC sec A','Pickup A prim','Tiempo','Curva','Rango I','Rango t','Atributo I','Atributo t','Base corriente'],normalized)
    def show_ranges():
        lines=[]
        for rec in records:
            lines.append(name(rec['relay']))
            for b in rec['blocks']:
                r=rec['rows'][key(b)]
                if r['status']!='SI' or r['ansi'] not in ANSI_ORDER:continue
                lines.append('  '+name(b)+' | I: '+(r['range_i'] or 'NO RESUELTO')+' | t: '+(r['range_t'] or 'NO RESUELTO'))
                for (bid,attr,sc,zero),(result,candidates,rejected) in READER.range_evidence.items():
                    if bid==key(b) and result:
                        for spec,source,field,raw,ru,proof in candidates:
                            lines.append('    '+attr+' <- '+field+' = '+raw+' ['+str(ru)+'] | '+proof)
        show_text(ui,'Rangos detectados de libreria (A primarios, dial o s)','\n'.join(lines))
        if win.winfo_exists():win.grab_set();win.lift()
    def diagnostic():
        rows=[]
        for rec in records:
            for b in rec['blocks']:
                r=rec['rows'][key(b)];ct=rec['cts'].get(r['ct']);typ=get(ct,'typ_id') if ct is not None else None;bt=get(b,'typ_id')
                rows.append((name(rec['relay']),name(b),state(b),r['ansi'],r['ct'],attr_hint(ct,['ptapset','itapset','stapset','e:ptapset','e:itapset','e:stapset','iorient','stapcon']) if ct is not None else '',attr_hint(typ,['primtaps','sectaps','Primtaps','Sectaps']) if typ is not None else '',attr_hint(b,list(PICKUP_ATTRS)+list(TIME_ATTRS)+list(FLAG_ATTRS)+list(CURVE_FIELDS)),name(bt) if bt is not None else '',r['ip'],r['td'],r['curve'],curve_read(b)[0] if cls(b)=='RelToc' else 'DT',rec.get('error','')))
        write_csv(folder,'03_diagnostico_lectura.csv',['Rele','Etapa','Estado','ANSI sugerido','TC','Tomas TC','Tipo TC','Atributos etapa','Tipo etapa','Pickup mostrado','Tiempo mostrado','Curva validada o propuesta','Curva detectada automaticamente','Pendientes del rele'],rows)
    raw_diagnostic()
    diagnostic()
    # Controls live above the scrollable table and are allocated first.
    ttk.Button(foot,text='Ver pendientes',command=show_issues).pack(side='left',padx=3)
    advanced=tk.Menubutton(foot,text='Opciones avanzadas',relief='raised',padx=6,pady=3)
    menu=tk.Menu(advanced,tearoff=False);advanced.configure(menu=menu);advanced.pack(side='left',padx=3)
    menu.add_command(label='Ver rangos de libreria y fuente',command=show_ranges)
    menu.add_command(label='Rangos comunes (opcional)',command=batch_ranges)
    menu.add_command(label='Proponer rangos de prueba',command=pilot_ranges)
    menu.add_command(label='No ajustar ninguna etapa',command=fixed_all)
    menu.add_command(label='Exportar diagnostico nativo',command=lambda:(raw_diagnostic(),diagnostic(),ui.mb.showinfo('Diagnostico',str(folder),parent=win)))
    def accept():
        temp={};errors=[]
        for rec in records:
            refresh(rec);v,err=error_for(rec)
            if err:errors.append(name(rec['relay'])+'\n'+err)
            else:temp[key(rec['relay'])]=v
        raw_diagnostic();diagnostic()
        if errors:
            show_issues();return
        if not review.get():ui.mb.showwarning('Validacion','Marque la confirmacion tecnica encima de la planilla.',parent=win);return
        result.update(temp);confirmed[0]=True;win.destroy()
    ttk.Button(foot,text='Confirmar y continuar',command=accept).pack(side='right',padx=4);ttk.Button(foot,text='Cancelar',command=win.destroy).pack(side='right',padx=4)
    win.bind('<Escape>',lambda e:win.destroy())
    win.grab_set();ui.root.wait_window(win)
    if not confirmed[0]:raise Cancel()
    general_export(folder,mapped,result,{},None,'INICIAL')
    return result

def general_export(folder,mapped,results,devs,res,status):
    """Compact paired rows, selected stages only; detailed audit remains in existing CSV."""
    proposed={};real={}
    for k,d in devs.items():
        for j,st in enumerate(d['stages']):
            ident=key(st['block']);real[ident]=(number(st['block'],st['pa'])*st['scale'],0 if st['ta']=='FIJO' else number(st['block'],st['ta'])*st['tscale'],st['initial'][2],st['initial'][3])
            if res:proposed[ident]=res[k][j]
    header=['Rele / reconectador','Modelo','TC (A/A)','I> 51 (A prim)','Curva 51','Dial o s 51','I>> 50 (A prim)','t>> (s)','I0> 51N (A prim)','Curva 51N','Dial o s 51N','I0>> 50N (A prim)','t0>> (s)']
    tables={}; highlights={}
    for label,source in [('Inicial',None),('Propuesta',proposed),('Leida',real)]:
        if label=='Propuesta' and not res:continue
        if label=='Leida' and not devs:continue
        rows=[]; marks=[]
        for relay,br,side,blocks in mapped:
            stages=[st for b,st,reason,r in results[key(relay)] if st is not None]
            typ=get(relay,'typ_id');tc=' | '.join(sorted({fmt(st['ct_pri'])+'/'+fmt(st['ct_sec']) for st in stages}))
            frow=['Funcion','',''];vrow=[name(relay),name(typ) if typ is not None else 'ElmRelay',tc];changed=[False]*3
            for a in ANSI_ORDER:
                matches=[st for st in stages if st['ansi']==a];st=next((st for st in matches if st.get('selected')),None);st=st or (matches[0] if matches else None)
                width=3 if a in ('51','51N') else 2
                if st is None:frow+=['—']*width;vrow+=['']*width;changed += [False]*width;continue
                nm=name(st['block'])+(' [FIJA]' if st['fixed'] else '')
                frow += [nm]+(['Curva','Tiempo (s)' if st['initial'][2]=='DT' else 'Dial'] if width==3 else ['Retardo'])
                old=st['initial'];v=old if source is None else source.get(key(st['block']),old)
                vrow += [fmt(v[0]),v[2],fmt(v[1])] if width==3 else [fmt(v[0]),fmt(v[1])]
                changed += [not math.isclose(v[0],old[0]),v[2]!=old[2],not math.isclose(v[1],old[1])] if width==3 else [not math.isclose(v[0],old[0]),not math.isclose(v[1],old[1])]
            rows.extend([frow,vrow]);marks.extend([[False]*len(header),changed])
        tables[label]=rows;highlights[label]=marks
        write_csv(folder,('03_planilla_general_inicial.csv' if label=='Inicial' else '07_planilla_general_'+label.lower()+'.csv'),header,rows)
    out=['<!doctype html><meta charset="utf-8"><title>Planilla general V7.8</title><style>body{font:14px Arial;margin:20px}table{border-collapse:collapse;margin-bottom:25px}td,th{border:1px solid #ccc;padding:6px}th{background:#91cc54}tr.func{background:#eef2f5;color:#43505b;font-size:12px}.changed{background:#fff09a}</style><h1>Planilla general de protecciones</h1><p>'+html.escape(status)+'</p><p>Corrientes en A primarios; dial adimensional; retardos en s. Las etapas adicionales activas se conservan en la planilla detallada y participan en la verificacion. Amarillo: cambio respecto al valor inicial.</p>']
    for label,rows in tables.items():
        out.append('<h2>'+label+'</h2><table><tr>'+''.join('<th>'+html.escape(x)+'</th>' for x in header)+'</tr>')
        for i,row in enumerate(rows):out.append(('<tr class="func">' if i%2==0 else '<tr>')+''.join(('<td class="changed">' if highlights[label][i][j] else '<td>')+html.escape(str(v))+'</td>' for j,v in enumerate(row))+'</tr>')
        out.append('</table>')
    path=folder/'Planilla_general.html';path.write_text('\n'.join(out),encoding='utf-8');return path

def signed_path(branches,edges,z):
    # Retroceso desde la barra fallada para identificar direccion geometrica.
    signs={}; u=z
    for e in reversed(edges):
        br=branches[e]; a=key(node(br,0)); b=key(node(br,1))
        if u==b: signs[e]=1; u=a
        elif u==a: signs[e]=-1; u=b
        else:raise ValueError('Ruta no consistente: '+e)
    return signs

def scalar_current(br,side,template,factor=1):
    return max(current(br,x.strip().format(side=side)) for x in template.split(','))*factor

# Configuracion explicita de comandos de PowerFactory 2021.
# iopt_net=0: AC balanceado; iopt_mde=1: IEC 60909;
# iopt_cur=0/1: maximo/minimo; iopt_allbus=0: seleccion del usuario.
def same_option(a,b):
    if hasattr(a,'GetFullName') and hasattr(b,'GetFullName'):
        return key(a)==key(b)
    return a==b

class NativeCalculations:
    def __init__(self,app,ldf,shc,folder,journal,say):
        self.app=app;self.ldf=ldf;self.shc=shc;self.folder=folder
        self.journal=journal;self.say=say;self.saved=set();self.config_logged=set();self.n=0
        self.path=folder/'05_ejecucion_calculos.csv'
        self.options=folder/'05_configuracion_calculos.csv'
        write_csv(folder,self.path.name,['N','Comando','Estado','Terminal','Falla','IEC max/min','Retorno','Validez API','Duracion s','Diagnostico'],[])
        write_csv(folder,self.options.name,['Comando','Atributo','Original','Configurado','Descripcion'],[])
        # Capturar todos los originales ANTES de modificar el metodo, pues
        # algunas opciones pueden depender de este. Restaurar metodo primero.
        for o,attrs in ((ldf,('iopt_net',)),(shc,('shcobj','Rf','Xf','iopt_shc','iopt_allbus','iopt_cur','iopt_mde'))):
            for a in attrs:
                if not o.HasAttribute(a):raise ValueError(cls(o)+' sin atributo requerido '+a)
                old=o.GetAttribute(a);self.journal.append((o,a,old));self.saved.add((key(o),a))
                self.append(self.options,(cls(o),a,str(old),'','CAPTURA ORIGINAL | '+desc(o,a)))
    def append(self,path,row):
        with path.open('a',encoding='utf-8',newline='') as f:csv.writer(f,delimiter=';').writerow(row)
    def set(self,o,a,v):
        ident=(key(o),a)
        try:
            if not o.HasAttribute(a):raise ValueError('Atributo no disponible')
            old=o.GetAttribute(a)
            if ident not in self.saved:
                self.journal.append((o,a,old));self.saved.add(ident)
            if not same_option(old,v):o.SetAttribute(a,v)
            actual=o.GetAttribute(a)
            if not same_option(actual,v):raise ValueError('Lectura posterior %s, esperado %s'%(actual,v))
            # La bitacora de ejecucion ya registra tipo, terminal y max/min.
            if a not in ('iopt_shc','shcobj','iopt_cur') and (not same_option(old,v) or ident not in self.config_logged):
                self.append(self.options,(cls(o),a,str(old),str(actual),desc(o,a)));self.config_logged.add(ident)
        except Exception as ex:
            self.append(self.options,(cls(o),a,'',str(v),'ERROR: '+str(ex)))
            raise ValueError('No se pudo configurar %s.%s: %s. Consulte 05_configuracion_calculos.csv'%(cls(o),a,ex))
    def output(self):
        try:
            x=self.app.GetOutputWindow().GetContent()
            return [str(y) for y in x] if not isinstance(x,str) else x.splitlines()
        except Exception:return None
    def execute(self,o,state,terminal=None,kind='',mode=''):
        self.n+=1;start=time.monotonic();rc=None;valid=None;err=''
        isldf=o is self.ldf
        try:
            rc=o.Execute()
            if rc!=0:raise RuntimeError('Execute() devolvio '+str(rc))
            # Versiones que no exponen la consulta de validez siguen usando
            # el retorno del comando y la verificacion de cada resultado.
            method='IsLdfValid' if isldf else 'IsShcValid'
            try:valid=getattr(self.app,method)()
            except Exception:valid=None
            if valid is not None and not valid:raise RuntimeError(method+' indica resultados no validos')
        except Exception as ex:err=str(ex)
        self.append(self.path,(self.n,cls(o),state,key(terminal) if terminal is not None else '',kind,mode,rc,valid,round(time.monotonic()-start,4),err or 'OK'))
        if err:
            after=self.output();msgs=[]
            if after is not None:
                msgs=after[-100:]
            lines=['Comando: '+cls(o),'Estado: '+state,'Terminal: '+(key(terminal) if terminal is not None else '-'),'Falla: '+kind+' | '+mode,'Retorno: '+str(rc),'Error: '+err,'Opciones vigentes:']
            for a in (('iopt_net',) if isldf else ('iopt_mde','iopt_cur','iopt_allbus','iopt_shc','shcobj','Rf','Xf')):
                lines.append(a+' = '+str(get(o,a,'NO DISPONIBLE')))
            lines+=['','Ultimos mensajes nativos PowerFactory (pueden incluir calculos previos):']+(msgs or ['Sin mensajes accesibles; revisar Ventana de Salida.'])
            (self.folder/'05_error_calculo.txt').write_text('\n'.join(lines),encoding='utf-8')
            loc=' | '+name(terminal)+' | '+kind+' '+mode if terminal is not None else ''
            raise ValueError(cls(o)+' fallo'+loc+' (retorno '+str(rc)+'). Consulte 05_error_calculo.txt y Ventana de Salida.')
    def flow(self,state):
        self.set(self.ldf,'iopt_net',0)
        self.execute(self.ldf,state)
    def prepare_faults(self):
        for a,v in (('iopt_mde',1),('iopt_allbus',0),('Rf',0.),('Xf',0.)):
            self.set(self.shc,a,v)
        self.say('[5] IEC 60909 | puntos criticos; proximos MAX y remotos MIN')
    def fault(self,state,terminal,kind,mode,rf=0.):
        # Fijar y comprobar todas las opciones antes de usar resultados.
        for a,v in (('iopt_mde',1),('iopt_allbus',0),('iopt_cur',mode),('iopt_shc',kind),('shcobj',terminal),('Rf',float(rf)),('Xf',0.)):
            self.set(self.shc,a,v)
        label=('MAX' if mode==0 else 'MIN')+' | R=%g ohm'%rf
        self.execute(self.shc,state,terminal,kind,label)
        return kind+' '+label


class FaultResultReader:
    """Resolve branch-side result variables only after a successful ComShc.
    Never replace branch current with total bus current. For zero-sequence,
    use 3*I0 (three-phase networks) or a native residual result. No scalar sum
    of phase magnitudes. Fail closed when no valid result is available."""
    def __init__(self,folder):self.folder=folder;self.cache={};self.audit=[];self.logged=set()
    def record(self,br,side,kind,ch,attrs,factor,reason):
        self.audit.append((key(br),side,kind,ch,','.join(attrs),factor,reason))
        write_csv(self.folder,'05_variables_automaticas.csv',['Rama','Lado','Falla','Canal','Variables','Factor','Estado'],self.audit)
    def read(self,br,side,kind,ch):
        ident=(cls(br),side,kind,ch)
        # m:I is the native short-circuit magnitude; Ikss is an initial
        # symmetrical alternative. For unbalanced faults require all 3 phases.
        if ch=='F':
            options=[((f'm:{a}:{side}',),1.) for a in ('Ikss','I')] if kind=='3psc' else [(tuple(f'm:{a}:{side}:{p}' for p in 'ABC'),1.) for a in ('Ikss','I')]
        else:
            options=[((f'm:I0:{side}',),3.),((f'm:I0x3:{side}',),1.)]
        cached=self.cache.get(ident)
        if cached in options:options=[cached]+[x for x in options if x!=cached]
        errors=[]
        for attrs,factor in options:
            try:
                if ch=='N':
                    label=compact(desc(br,attrs[0]))
                    if factor==3 and ('3I0' in label or 'I0X3' in label or 'RESIDUAL' in label):raise ValueError('Descripcion residual contradictoria con I0: '+label)
                val=max(current(br,a) for a in attrs)*factor
            except Exception as ex:errors.append(str(ex));continue
            logkey=(key(br),side,kind,ch,attrs,factor)
            self.cache[ident]=(attrs,factor)
            if logkey not in self.logged:
                self.logged.add(logkey);self.record(br,side,kind,ch,attrs,factor,'LECTURA A PRIMARIOS')
            return val
        self.record(br,side,kind,ch,tuple(a for aa,f in options for a in aa),0,' | '.join(errors))
        raise ValueError('No se pudo leer corriente de rama '+name(br)+' / '+side+' / '+kind+' / '+ch+'. Consulte 05_variables_automaticas.csv.')


def plan_changes(devs,res):
    edits=[]; used=set()
    for k,d in sorted(devs.items()):
        for st,a in zip(d['stages'],res[k]):
            if not flag_ok(st) or not owns(st['relay'],st['block']):raise ValueError('Habilitacion/instancia cambio: '+st['label'])
            verify_curve_model(st)
            for attr,original,new,scale in [(st['pa'],st['pv'],a[0],st['scale']),(st['ta'],st['tv'],a[1],st['tscale'])]:
                if attr=='FIJO':continue
                if not math.isclose(number(st['block'],attr),original,rel_tol=1e-8,abs_tol=1e-9):raise ValueError('Ajuste cambio desde lectura inicial: '+st['label'])
                v=new/scale
                if math.isclose(original,v,rel_tol=1e-9,abs_tol=1e-9):continue
                if not st['fixed'] and st.get('specs') is not None:
                    spec=st['specs'][0 if attr==st['pa'] else 1]
                    if not spec_contains(spec,new,True):raise ValueError('Propuesta fuera del rango validado: '+st['label']+' '+attr)
                if st['fixed']:raise ValueError('Intento de modificar etapa bloqueada')
                ident=(key(st['block']),attr)
                if ident in used:raise ValueError('Atributo duplicado: '+str(ident))
                used.add(ident); edits.append((st,attr,original,v))
    return edits

def create_backups(edits, backups, folder):
    per=defaultdict(list)
    for st,attr,old,new in edits:per[key(st['relay'])].append((st,attr,old,new))
    rows=[]
    for rid, changes in sorted(per.items()):
        relay=changes[0][0]['relay']; parent=relay.GetParent()
        suffix='_BACKUP_'+datetime.now().strftime('%Y%m%d_%H%M%S_%f')
        copy=parent.AddCopy(relay,name(relay)+suffix)
        if copy is None or key(copy)==key(relay):raise ValueError('No se pudo duplicar '+rid)
        backups.append(copy)
        copy.SetAttribute('outserv',1)
        if get(copy,'outserv')!=1:raise ValueError('Copia no quedo fuera de servicio: '+key(copy))
        blocks=unique(contents(copy,'*.RelToc')+contents(copy,'*.RelIoc'))
        for st,attr,old,new in changes:
            original=st['block']; relative=key(original)[len(rid):]
            target=blocks.get(key(copy)+relative)
            if target is None or not owns(copy,target) or not math.isclose(number(target,attr),old,rel_tol=1e-7,abs_tol=1e-8):raise ValueError('Copia de etapa no verificada: '+st['label']+' '+attr)
        rows.append((rid,key(copy),'FUERA_SERVICIO',len(changes)))
    write_csv(folder,'08_copias_seguridad.csv',['Original','Copia','Estado','Atributos verificados'],rows)

def apply_changes(edits,journal):
    for st,attr,old,new in edits:
        if not flag_ok(st):raise ValueError('Etapa dejo de estar habilitada: '+st['label'])
        journal.append((st['block'],attr,old))
        st['block'].SetAttribute(attr,new)
        if not math.isclose(number(st['block'],attr),new,rel_tol=1e-7,abs_tol=1e-8):raise ValueError('Escritura no confirmada '+st['label']+' '+attr)
    for st,attr,old,new in edits:
        if not flag_ok(st):raise ValueError('Habilitacion alterada al escribir '+st['label'])
        if attr==st['pa'] and st.get('base')=='pu via Ipsetr':
            actual=number(st['block'],'Ipsetr')*st['ct_pri']/st['ct_sec']
            if not math.isclose(actual,new*st['scale'],rel_tol=1e-6,abs_tol=1e-6):raise ValueError('Ipsetr no confirma pickup primario escrito: '+st['label'])
        if not math.isclose(number(st['block'],attr),new,rel_tol=1e-7,abs_tol=1e-8):raise ValueError('Ajuste alterado por dependencia '+st['label'])
        if attr==st['pa']:
            primary=native_primary_read(st['block'])
            if any(not math.isclose(v,new*st['scale'],rel_tol=1e-5,abs_tol=1e-4) for _,v in primary):raise ValueError('Pickup primario nativo no coincide tras escribir: '+st['label'])
        verify_curve_model(st)

def rollback(journal):
    errors=[]
    for o,a,v in reversed(journal):
        try:
            o.SetAttribute(a,v)
            if not math.isclose(number(o,a),v,rel_tol=1e-7,abs_tol=1e-8):raise ValueError('lectura diferente')
        except Exception as e:errors.append(key(o)+' '+a+' '+str(e))
    return errors

def svg(route,settings,devs,signs,imax,imin=None):
    W,H=1020,490; l,r,t,b=75,720,20,420
    entries=[(st,a,signs[j]) for j,k in enumerate(route) for st,a in zip(devs[k]['stages'],settings[k])]
    if not entries:return ''
    xmin=max(.000001,min([a[0] for st,a,d in entries]+([imin] if imin is not None and imin>0 else []))*.8); xmax=max(xmin*10,imax*1.25,max(a[0] for st,a,d in entries)*20)
    X=lambda i:l+(r-l)*math.log(i/xmin)/math.log(xmax/xmin)
    Y=lambda v:b-(b-t)*math.log(max(.001,v)/.001)/math.log(1000/.001)
    esc=html.escape; out=['<svg viewBox="0 0 1020 490" xmlns="http://www.w3.org/2000/svg" style="background:white;width:100%">']
    for exp in range(int(math.floor(math.log10(xmin))),int(math.ceil(math.log10(xmax)))+1):
        for mul in (1,2,5):
            v=mul*10**exp
            if xmin<=v<=xmax:
                x=X(v);out.append('<path d="M%.2f 20 V420" stroke="#ddd"/><text x="%.2f" y="438" font-size="10" text-anchor="middle">%g</text>'%(x,x,v))
    for e in range(-3,4):
        v=10**e;y=Y(v);out.append('<path d="M75 %.2f H720" stroke="#ddd"/><text x="68" y="%.2f" font-size="11" text-anchor="end">%g</text>'%(y,y+4,v))
    for current_ref,label in ((imin,'I min ref'),(imax,'I max ref')):
        if current_ref is not None and xmin<=current_ref<=xmax:
            x=X(current_ref);out.append('<path d="M%.2f 20 V420" stroke="#b45309" stroke-dasharray="5 4"/><text x="%.2f" y="15" font-size="10" text-anchor="middle">%s</text>'%(x,x,label))
    for j,(st,a,d) in enumerate(entries):
        color='hsl(%d,65%%,38%%)'%((j*137)%360);pts=[]
        for n in range(401):
            i=xmin*(xmax/xmin)**(n/400);v=stage_trip(a,i*d)
            if math.isfinite(v) and v<=1000:pts.append('%.2f,%.2f'%(X(i),Y(v)))
        if pts:out.append('<polyline points="%s" stroke="%s" stroke-width="2" fill="none"/>'%(' '.join(pts),color))
        if j<22:out.append('<text x="730" y="%d" font-size="10" fill="%s">%s</text>'%(35+j*17,color,esc((st['label']+' '+st['ansi']+(' (0s)' if a[1]==0 else ''))[:48])))
    out.append('<rect x="75" y="20" width="645" height="400" fill="none" stroke="#333"/><text x="398" y="466" text-anchor="middle" font-size="12">Corriente primaria [A]</text><text transform="translate(16,220) rotate(-90)" text-anchor="middle" font-size="12">Tiempo de funcion [s]</text></svg>')
    return ''.join(out)

def report(folder,groups,devs,initial,res,faults,status,route_refs=None):
    esc=html.escape; out=['<!doctype html><meta charset="utf-8"><title>Coordinacion V7.8</title><style>body{font:15px Arial;max-width:1200px;margin:30px auto;color:#173047}section{border-top:1px solid #bbb}small{color:#555}</style><h1>Curvas de sobrecorriente 50/51 y 50N/51N</h1><p>'+esc(status)+'</p><p>Curvas analiticas de etapas habilitadas no direccionales; ecuaciones IEC/DT con limites de corriente y tiempo de la caracteristica seleccionada (sin simulacion de logica interna de fabricante). No equivalen a la secuencia real de disparo/recierre ni a un estudio integral con fusibles. Cada curva usa A primarios del lado de medida del equipo; si se comparan tensiones distintas, no es una base de corriente comun. Las lineas verticales indican extremos de referencia medidos en la ruta (no necesariamente en un solo equipo). CTI: casos reales de rama y barrido interpolado de pares; no certifica fallas no simuladas. 0 s se dibuja a 0.001 s por escala logaritmica.</p>']
    for idx,((s,ch,route,signs),buses) in enumerate(sorted(groups.items()),1):
        refs=[abs(i) for i in (route_refs.get((s,ch,route,signs),[]) if route_refs is not None else [i for k in route for i in faults.get((s,k),[])]) if abs(i)>0];imax=max(refs or [1000]);imin=min(refs) if refs else None
        out.append('<section><h2>Ruta %d | %s | %s</h2><p>%s</p><small>%s</small><h3>Antes</h3>'%(idx,esc(s),esc(ch),esc(' → '.join(devs[k]['label'] for k in route)),esc(', '.join(buses))))
        out.append(svg(route,initial,devs,signs,imax,imin));out.append('<h3>Despues propuesto</h3>');out.append(svg(route,res,devs,signs,imax,imin) if res else '<p>Sin solucion comun demostrada.</p>');out.append('</section>')
    p=folder/'Curvas.html';p.write_text('\n'.join(out),encoding='utf-8');return p
# V7.2: criterios del estudio, traslados topologicos y minima intervencion.
# Los porcentajes son preferencias de busqueda; el limite inferior de carga
# de fase y la no reduccion de tierra (sin medicion de desbalance) son filtros.

def criteria_dialog(ui):
    tk=ui.tk; from tkinter import ttk
    win=tk.Toplevel(ui.root);win.title('Criterios generales de coordinacion - V7.8');fit_dialog(win,890,680)
    win.attributes('-topmost',True)
    tk.Label(win,text='Criterios generales de coordinacion',font=('Arial',15,'bold')).pack(anchor='w',padx=12,pady=9)
    tk.Label(win,text='Red balanceada: 3I0 de carga ideal = 0 A. No se solicita por equipo.\nLos porcentajes orientan la busqueda; se conservan los ajustes existentes si son admisibles.\nLa sensibilidad y los limites de libreria se verifican internamente.',justify='left').pack(anchor='w',padx=12)
    frame=tk.Frame(win);frame.pack(fill='x',padx=12,pady=10)
    for j,t in enumerate(('Funcion / referencia','Minimo (%)','Maximo (%)')):tk.Label(frame,text=t,bg='#92cd50',font=('Arial',10,'bold'),padx=8,pady=6).grid(row=0,column=j,sticky='ew')
    frame.columnconfigure(0,weight=1)
    defs=[('51','Carga maxima del estado actual',120,200),('50','Falla 3F franca: terminal proximo aguas abajo',60,80),('51N','Pickup 51 resultante del mismo rele',10,30),('50N','Falla 1F-T franca: terminal proximo aguas abajo',60,80)]
    vals={}
    for i,(a,label,lo,hi) in enumerate(defs,1):
        tk.Label(frame,text=a+'  |  '+label,anchor='w').grid(row=i,column=0,sticky='ew',pady=5)
        vals[a]=(tk.StringVar(value=str(lo)),tk.StringVar(value=str(hi)))
        for j,var in enumerate(vals[a],1):ttk.Entry(frame,textvariable=var,width=12).grid(row=i,column=j,padx=4,pady=5)
    bar=tk.Frame(win);bar.pack(fill='x',padx=12,pady=5)
    tk.Label(bar,text='Margen minimo entre pares (ms)').pack(side='left');ms=tk.StringVar(value='150');ttk.Entry(bar,textvariable=ms,width=12).pack(side='left',padx=8)
    extra=tk.Frame(win);extra.pack(fill='x',padx=12,pady=4)
    rf2=tk.StringVar(value='20');rf1=tk.StringVar(value='400');hops=tk.StringVar(value='2')
    for j,(label,var) in enumerate((('R falla 2F remota (ohm)',rf2),('R falla 1F-T remota (ohm)',rf1),('Tramos de linea hasta falla proxima',hops))):
        tk.Label(extra,text=label,anchor='w').grid(row=j,column=0,sticky='w',pady=2)
        ttk.Entry(extra,textvariable=var,width=12).grid(row=j,column=1,padx=8,pady=2)
    tk.Label(win,text='Primero conservar ajustes; luego dial/retardo; pickup solo si hace falta.\nFase primero, tierra despues; CTI conjunto en fallas 1F-T.\nSe simulan puntos criticos, no todos los nodos. 150 ms no es un margen universal.',justify='left').pack(anchor='w',padx=12,pady=5)
    buttons=tk.Frame(win);buttons.pack(fill='x',padx=12,pady=8);result={}
    def reset():
        for a,l,x,y in defs:vals[a][0].set(str(x));vals[a][1].set(str(y))
        ms.set('150');rf2.set('20');rf1.set('400');hops.set('2')
    def ok():
        try:
            d={a:tuple(float(v.get().replace(',','.'))/100 for v in vv) for a,vv in vals.items()};cti=float(ms.get().replace(',','.'))/1000
            if not math.isfinite(cti) or cti<=0 or any(not all(math.isfinite(x) for x in v) or not 0<v[0]<=v[1] for v in d.values()) or d['51'][0]<1:raise ValueError('Revise porcentajes (51 minimo >=100%) y margen positivo.')
            r2=float(rf2.get().replace(',','.'));r1=float(rf1.get().replace(',','.'));h=int(hops.get())
            if not all(math.isfinite(x) and x>=0 for x in (r2,r1)) or not 1<=h<=3:raise ValueError('Resistencias no negativas; tramos proximos: 1, 2 o 3.')
            result.update(d);result['cti']=cti;result['ksens']=1.5;result['seconds']=120.;result['rf2']=r2;result['rf1']=r1;result['near_hops']=h;win.destroy()
        except Exception as e:ui.mb.showwarning('Criterios',str(e),parent=win)
    ttk.Button(buttons,text='Restablecer',command=reset).pack(side='left');ttk.Button(buttons,text='Confirmar y continuar',command=ok).pack(side='right');ttk.Button(buttons,text='Cancelar',command=win.destroy).pack(side='right',padx=6)
    win.grab_set();ui.root.wait_window(win)
    if not result:raise Cancel()
    return result


def branch_switch_objects(br):
    """Physical controls on this exact edge. Do not use a relay as a switch."""
    ss={}
    if cls(br)=='ElmCoup':ss[key(br)]=(br,-1)
    for i in range(3 if cls(br)=='ElmTr3' else 2):
        c=cubicle(br,i)
        if c is not None:
            for sw in contents(c,'*.StaSwitch'):ss[key(sw)]=(sw,i)
    return ss


def equal_setting(a,b):
    return a[2:]==b[2:] and all(math.isclose(x,y,rel_tol=2e-7,abs_tol=1e-7) for x,y in zip(a[:2],b[:2]))


def setting_cost(devs,k,x):
    changed=set();n=0;delta=0.
    for st,a,b in zip(devs[k]['stages'],devs[k]['initial'],x):
        if not equal_setting(a,b):
            changed.add(key(st['relay']));n+=1;delta+=abs(a[0]-b[0])/max(a[0],1e-9)+abs(a[1]-b[1])/max(a[1],.01)
    return changed,n,delta


def solution_cost(devs,res):
    equipment=set();n=0;delta=0.
    for k,x in res.items():
        e,f,d=setting_cost(devs,k,x);equipment.update(e);n+=f;delta+=d
    return len(equipment),n,delta,equipment


def preferred_bounds(st,k,devs,loads,near,criteria,phase):
    a=st['ansi'];lo,hi=criteria[a]
    if a=='51':refs=[max(loads.get(k,[]) or [0.])]
    elif a=='51N':
        # Same physical relay, preferably its selected active 51 stage.
        ref=[];rid=key(st['relay'])
        for fk,d in devs.items():
            if fk not in phase:continue
            for s,x in zip(d['stages'],phase[fk]):
                if s['ansi']=='51' and key(s['relay'])==rid:ref.append((not s.get('selected',False),x[0]))
        refs=[sorted(ref)[0][1]] if ref else []
    else:refs=[x[1] for x in near.get(k,[]) if x[1]>0]
    return [(lo*r,hi*r) for r in refs if r>0]


def axis_v72(spec,limit,initial,lower,anchors):
    v,complete=select_axis(spec,limit,initial,lower,anchors)
    # Include actual current value and nearest legal neighbours (not rounded
    # off-grid): preserve existing settings and search small changes first.
    kind,p=spec;extra=[]
    if kind=='step':
        lo,hi,step=p;last=int(math.floor((hi-lo)/step+1e-8))
        for a in [initial]+list(anchors):
            j=round((a-lo)/step)
            for q in (j-1,j,j+1):
                x=round(lo+q*step,12)
                if 0<=q<=last and x+EPS>=lower:extra.append(x)
    elif kind=='list':
        extra.extend(sorted((x for x in p if x+EPS>=lower),key=lambda x:abs(x-initial))[:3])
    if initial+EPS>=lower and spec_contains(spec,initial,True):
        v=[x for x in v if not math.isclose(x,initial,rel_tol=2e-7,abs_tol=1e-7)];extra=[x for x in extra if not math.isclose(x,initial,rel_tol=2e-7,abs_tol=1e-7)];extra.append(initial)
    return sorted(set(v+extra)),complete


def make_domains_v72(devs,channel,loads,faults,near,criteria,phase):
    out={};stats={};prefs={};rows=[]
    for k,d in devs.items():
        if not k.endswith('::'+channel):continue
        ff=[abs(i) for i in faults.get(k,[])];load=max(loads.get(k,[]) or [0.]);low=criteria['51'][0]*load if channel=='F' else 0.
        per=[];complete=True;pref=[]
        adjustable=sum(not st['fixed'] for st in d['stages']);axis=max(3,min(9,int(5000**(1/max(1,2*adjustable)))))
        for st in d['stages']:
            a=st['initial'];ip,td,curve,di=a;bands=preferred_bounds(st,k,devs,loads,near,criteria,phase);pref.append(bands)
            # No automatic reduction of ground pickup without real residual measurements.
            floor=low if channel=='F' else ip
            if not ff: candidates=[a];note='SIN FALLAS EN ESCENARIOS ELEGIDOS: FIJO'
            elif st['fixed']:candidates=[a] if ip+EPS>=floor else [];note='FIJO'
            else:
                si,stt=st['specs'];anchors=[x for band in bands for x in band]+([min(ff)/criteria['ksens'],min(ff),max(ff)] if ff else [])
                # Keep native grid, sample only a bounded number of its points.
                ii,ci=axis_v72(si,axis,ip,floor,anchors)
                tt,ct=axis_v72(stt,max(axis,17),td,0.,[td+criteria['cti'],max(0,td-criteria['cti']),td*1.25,td*.75,td*.5,td*1.5,td*2,td*3])
                complete=complete and ci and ct
                candidates=list(itertools.product(ii,tt,[curve],[di]));note='DOMINIO NATIVO MUESTREADO' if not(ci and ct) else 'DOMINIO NATIVO COMPLETO'
            def penalty(x):return sum(max(0.,a1-x[0],x[0]-b1)/max(ip,1.) for a1,b1 in bands)
            candidates.sort(key=lambda x:(not equal_setting(a,x),not math.isclose(x[0],ip,rel_tol=2e-7,abs_tol=1e-7),abs(x[0]-ip)/ip+abs(x[1]-td)/max(td,.01),penalty(x),x[:2]))
            # Bound per-stage Cartesian size, but mark loss of completeness.
            if len(candidates)>100:complete=False;candidates=candidates[:100]
            per.append(candidates)
            rows.append((k,st['label'],st['ansi'],ip,load,str(bands),floor,len(candidates),note))
        size=math.prod(map(len,per));limit=30000
        if size>limit:complete=False
        # Enumerate by number of changed stages so the truncated product does
        # not exhaust its budget before considering earlier-stage changes.
        unchanged=[[x for x in c if equal_setting(x,st['initial'])] for c,st in zip(per,d['stages'])]
        changed=[[x for x in c if not equal_setting(x,st['initial'])] for c,st in zip(per,d['stages'])]
        def combos():
            n=len(per)
            for j in range(n+1):
                for ids in itertools.combinations(range(n),j):
                    s=set(ids);yield from itertools.product(*(changed[i] if i in s else unchanged[i] for i in range(n)))
        test_current=min(ff)/criteria['ksens'] if ff else None
        out[k]=[x for x in itertools.islice(combos(),limit) if test_current is None or math.isfinite(trip(x,test_current))]
        prefs[k]=pref;stats[k]=(complete,size,axis,len(out[k]))
    return out,stats,prefs,rows


def solve_min_v72(devs,domains,comparisons,seconds,already=(),cross=(),prefs=None,spans=()):
    """Deterministic branch-and-bound on sampled domains. Lexicographic cost.
    cross: (primary N key or None, backup N key or None, Ip,Ib, fixed F times, CTI).
    No global optimality claim if sampled, timed out or sequential F/N.
    """
    deadline=time.monotonic()+max(.01,seconds);already=set(already);prefs=prefs or {}
    constraints=defaultdict(list);adj=defaultdict(set);unary=defaultdict(list);impossible=False
    def ok(a,b,dt):return math.isfinite(a) and math.isfinite(b) and b-a+EPS>=dt
    for p,b,ip,ib,dt,*_ in comparisons:
        constraints[(p,b)].append((ip,ib,math.inf,math.inf,dt));adj[p].add(b);adj[b].add(p)
    for p,b,ip,ib,tp,tb,dt in cross:
        if p is None and b is None:
            if not ok(tp,tb,dt):impossible=True
        elif p is None:unary[b].append((False,ib,tp,tb,dt))
        elif b is None:unary[p].append((True,ip,tp,tb,dt))
        else:constraints[(p,b)].append((ip,ib,tp,tb,dt));adj[p].add(b);adj[b].add(p)
    if impossible:return 'SIN_SOLUCION_CON_FASE_FIJA',None
    constraints={k:tuple(sorted(set(v))) for k,v in constraints.items()}
    span_by_pair=defaultdict(list)
    for span in spans:span_by_pair[span[:2]].append(span)
    from functools import lru_cache
    @lru_cache(maxsize=120000)
    def _cached(setting,signatures,i):return trip(setting,i)
    def t_cached(setting,i):return _cached(setting,tuple(getattr(a[2],'signature',str(a[2])) for a in setting),i)
    def check():
        if time.monotonic()>=deadline:raise Limit()
    def passes(k,x):
        for primary,i,tp,tb,dt in unary[k]:
            if not (ok(min(tp,t_cached(x,i)),tb,dt) if primary else ok(tp,min(tb,t_cached(x,i)),dt)):return False
        return True
    def pair(a,x,b,y):
        for ip,ib,tp,tb,dt in constraints.get((a,b),()):
            if not ok(min(tp,t_cached(x,ip)),min(tb,t_cached(y,ib)),dt):return False
        for ip,ib,tp,tb,dt in constraints.get((b,a),()):
            if not ok(min(tp,t_cached(y,ip)),min(tb,t_cached(x,ib)),dt):return False
        # Check thresholds of candidate curves on the same paired interpolation.
        # Cheap sampled/native constraints above reject most infeasible pairs first.
        for span in tuple(span_by_pair.get((a,b),()))+tuple(span_by_pair.get((b,a),())):
            ss={a:x,b:y}
            for p,q,ip,ib,dt,sc,f in span_breakpoints(span,ss):
                if not ok(t_cached(ss[p],ip),t_cached(ss[q],ib),dt):return False
        return True
    def pref_cost(k,x):return sum(max(0.,l-a[0],a[0]-h)/max(st['initial'][0],1.) for a,st,bb in zip(x,devs[k]['stages'],prefs.get(k,[])) for l,h in bb)
    costs={};data={};best=[None,None]
    def evaluate(sol):
        eq=set(already);n=0;d=0.;pr=0.
        for k,x in sol.items():
            e,f,v,z=costs[k][x];eq.update(e);n+=f;d+=v;pr+=z
        return (len(eq),n,d,pr)
    def dfs(d,assigned,eq,n,delta,pen):
        check()
        if best[0] is not None and (len(eq),n,delta,pen)>=best[0]:return
        if not d:
            best[:]=[(len(eq),n,delta,pen),dict(assigned)];return
        # Fixed domains first, then highly constrained small domains.
        a=min(d,key=lambda k:(len(d[k]),-len(adj[k]),k))
        for x in d[a]:
            check();e,f,v,z=costs[a][x];ne=eq|e;nn=n+f;nv=delta+v;nz=pen+z
            if best[0] is not None and (len(ne),nn,nv,nz)>=best[0]:continue
            nd={k:ys for k,ys in d.items() if k!=a};good=True
            for b in sorted(adj[a]):
                if b in assigned:
                    if not pair(a,x,b,assigned[b]):good=False;break
                elif b in nd:
                    ys=[]
                    for y in nd[b]:
                        check()
                        if pair(a,x,b,y):ys.append(y)
                    if not ys:good=False;break
                    nd[b]=ys
            if good:
                assigned[a]=x;dfs(nd,assigned,ne,nn,nv,nz);assigned.pop(a,None)
    try:
        ini={k:devs[k]['initial'] for k in domains}
        if all(x in domains[k] and passes(k,x) for k,x in ini.items()) and all(pair(a,ini[a],b,ini[b]) for a,b in constraints):return 'AJUSTES_EXISTENTES_VALIDOS',ini
        for k,v in domains.items():
            check();data[k]=[];costs[k]={}
            for x in v:
                check()
                if not passes(k,x):continue
                e,n,d=setting_cost(devs,k,x);costs[k][x]=(e,n,d,pref_cost(k,x));data[k].append(x)
            if not data[k]:return 'SIN_SOLUCION_EN_DOMINIO',None
            data[k].sort(key=lambda x:(len(costs[k][x][0]-already),*costs[k][x][1:]))
        ini={k:next((x for x in v if all(equal_setting(a,b) for a,b in zip(x,devs[k]['initial']))),None) for k,v in data.items()}
        if all(x is not None for x in ini.values()) and all(pair(a,ini[a],b,ini[b]) for a,b in constraints):return 'AJUSTES_EXISTENTES_VALIDOS',ini
        dfs(data,{},set(already),0,0.,0.)
        return ('MINIMO_EN_DOMINIO' if best[1] is not None else 'SIN_SOLUCION_EN_DOMINIO'),best[1]
    except Limit:return ('FACTIBLE_BUSQUEDA_PARCIAL' if best[1] is not None else 'BUSQUEDA_INCOMPLETA'),best[1]


def cross_with_phase(devs,events,phase,cti):
    out=[]
    for s,z,p,b,reading in events:
        pn=[k for k in p if k.endswith('::N')];bn=[k for k in b if k.endswith('::N')]
        if len(pn)>1 or len(bn)>1:raise ValueError('Varios canales de tierra en una posicion')
        tp=min((trip(phase[k],reading[k]) for k in p if k in phase),default=math.inf)
        tb=min((trip(phase[k],reading[k]) for k in b if k in phase),default=math.inf)
        out.append((pn[0] if pn else None,bn[0] if bn else None,reading[pn[0]] if pn else 0.,reading[bn[0]] if bn else 0.,tp,tb,cti))
    return out




def critical_plan(paths,branches,protected,start_edges,hops,rf2,rf1):
    """One near point per energized protected zone. Remote: all entrances
    to downstream protection zones plus longest path to a leaf of each
    immediate branch of the zone. No short circuit on every terminal.
    Distance is a proxy (km when available); not guaranteed min fault.
    Return unique native tasks and their zone/reason associations.
    """
    protected=set(protected); start_edges=set(start_edges)
    selected={z:tuple(es) for z,es in paths.items() if any(e in start_edges for e in es)}
    children=defaultdict(list)
    for z,es in selected.items():children[es[:-1]].append((z,es))
    def length(e):
        o=branches[e]
        if cls(o)!='ElmLne':return 0.
        x=get(o,'dline');u=unit(o,'dline').lower().strip()
        try:
            if u in ('km','m') and float(x)>=0:return float(x)/(1000 if u=='m' else 1)
        except (ValueError,TypeError):pass
        return 0.
    zone=defaultdict(list);missing=[]
    for z,es in selected.items():
        pp=[i for i,e in enumerate(es) if e in protected]
        if not pp:
            missing.append(z);continue
        j=pp[-1];zone[es[j]].append((z,es,j))
    if missing:raise ValueError('Terminales sin proteccion de fase/tierra en area: '+', '.join(missing[:5]))
    tasks=defaultdict(set);audit=[]
    def add(e,z,role,reason,es,j):
        for kind,mode,r in ((('3psc',0,0.),('spgf',0,0.)) if role=='PROXIMA' else (('2psc',1,rf2),('spgf',1,rf1))):
            tasks[(z,kind,mode,r)].add((e,role))
        audit.append((e,z,role,reason,sum(cls(branches[x])=='ElmLne' for x in es[j+1:]),sum(length(x) for x in es[j+1:]),len(es[j+1:])))
    for e,items in sorted(zone.items()):
        def dist(item):
            z,es,j=item;tail=es[j+1:]
            return (sum(length(x) for x in tail),sum(cls(branches[x])=='ElmLne' for x in tail),len(tail),z)
        def near_rank(item):
            z,es,j=item;n=sum(cls(branches[x])=='ElmLne' for x in es[j+1:])
            return (abs(n-hops),n>hops,dist(item),z)
        z,es,j=min(items,key=near_rank);add(e,z,'PROXIMA','TRAMOS OBJETIVO O PUNTO DISPONIBLE',es,j)
        # All boundary terminals immediately before the next protection.
        remote={};leaves=defaultdict(list)
        for item in items:
            z,es,j=item;cc=children.get(es,[])
            if any(ce[-1] in protected for _,ce in cc):remote[z]=(item,'LIMITE ANTES DE SIGUIENTE PROTECCION')
            if not cc:
                # Group by first outgoing path after zone entrance; select
                # longest leaf per outgoing branch, not each load lateral.
                branch=es[j+1] if len(es)>j+1 else e
                leaves[branch].append(item)
        for v in leaves.values():
            item=max(v,key=dist);remote.setdefault(item[0],(item,'EXTREMO RAMAL PRINCIPAL POR DISTANCIA'))
        if not remote:
            item=max(items,key=dist);remote[item[0]]=(item,'EXTREMO DISPONIBLE')
        for (z,(item,reason)) in sorted(remote.items()):
            _,es,j=item;add(e,z,'REMOTA',reason,es,j)
    # A protected edge with no zone terminal is a structural omission.
    expected={e for es in selected.values() for e in es if e in protected}
    if expected-set(zone):raise ValueError('Zona sin terminal propio: '+', '.join(sorted(expected-set(zone))))
    return dict(tasks),audit


def paired_spans(comps):
    """Analytical approximation between measured extreme paired currents.
    No assumption that upstream and downstream amperes are identical."""
    by=defaultdict(list)
    for p,b,ip,ib,dt,s,f in comps:by[(p,b,dt,s)].append((abs(ip),abs(ib),f))
    spans=[]
    for (p,b,dt,s),v in sorted(by.items()):
        lo=min(v);hi=max(v)
        if lo[:2]!=hi[:2]:spans.append((p,b,lo[0],lo[1],hi[0],hi[1],dt,s))
    return spans


def pair_current(a,b,t):
    return a*math.exp(math.log(b/a)*t) if a>0 and b>0 else a+(b-a)*t


def span_samples(spans,n=64):
    out=[]
    for p,b,ip0,ib0,ip1,ib1,dt,s in spans:
        for j in range(1,n):
            t=j/n;out.append((p,b,pair_current(ip0,ip1,t),pair_current(ib0,ib1,t),dt,s,'BARRIDO ANALITICO %d/%d'%(j,n)))
    return out


def span_breakpoints(span,settings):
    p,b,ip0,ib0,ip1,ib1,dt,s=span;ts={0.,1.}
    for k,a,c in ((p,ip0,ip1),(b,ib0,ib1)):
        if a==c:continue
        for ip,td,curve,di in settings[k]:
            for i in (ip,ip*getattr(curve,'imin',1.),ip*getattr(curve,'imax',math.inf)):
                if not math.isfinite(i) or not min(a,c)<=i<=max(a,c):continue
                t=math.log(i/a)/math.log(c/a) if min(a,c)>0 else (i-a)/(c-a)
                if 0<=t<=1:ts.update((max(0.,t-1e-7),t,min(1.,t+1e-7)))
    return [(p,b,pair_current(ip0,ip1,t),pair_current(ib0,ib1,t),dt,s,'BARRIDO UMBRAL') for t in sorted(ts)]


def time_only_domains(devs,domains):
    return {k:[x for x in v if all(math.isclose(a[0],b[0],rel_tol=2e-7,abs_tol=1e-7) for a,b in zip(x,devs[k]['initial']))] for k,v in domains.items()}


def solve_priority(devs,domains,comps,seconds,**kwargs):
    start=time.monotonic()
    fixed_pickup=time_only_domains(devs,domains)
    if all(fixed_pickup.values()):
        status,res=solve_min_v72(devs,fixed_pickup,comps,max(.05,seconds*.55),**kwargs)
        if res is not None:return 'SOLO_TIEMPOS | '+status,res
    status,res=solve_min_v72(devs,domains,comps,max(.05,seconds-(time.monotonic()-start)),**kwargs)
    return 'TIEMPOS_Y_PICKUP | '+status,res

def run(app):
    CURVE_CACHE.clear(); READER.clear(); DOMAIN_STATS.clear()
    ui=UI(); folder=None; cmd_saved=[]; log=[]; applied=[]; backups=[]; committed=False
    def say(msg):
        msg=str(msg); log.append(msg); app.PrintPlain(msg)
        if folder: (folder/'Bitacora.txt').write_text('\n'.join(log),encoding='utf-8')
    try:
        if not app.GetActiveProject(): raise ValueError('Active un proyecto y un caso de estudio.')
        if not ui.yes('Estudio fuera de linea','Ejecute en una COPIA del proyecto. Se estudia la configuracion actual, sin abrir ni cerrar equipos. Solo se escribiran ajustes en esta COPIA previa confirmacion final. ¿Continuar?'): return
        out=ui.fd.askdirectory(title='Carpeta de salida',parent=ui.root)
        if not out: raise Cancel()
        folder=Path(out)/('Coordinacion_V7_8_'+datetime.now().strftime('%Y%m%d_%H%M%S_%f')); folder.mkdir(exist_ok=False)
        say('[1] Escaneo ElmFeeder')
        feeders=sorted(objs(app,'ElmFeeder'),key=lambda o:(name(o),key(o)))
        if not feeders: raise ValueError('No hay ElmFeeder en el caso activo')
        n=ui.num('Alimentadores','¿Cuantos alimentadores desea estudiar en su configuracion actual?',min(2,len(feeders)),True)
        if not 1<=n<=len(feeders): raise ValueError('Cantidad fuera del rango')
        selected=ui.pick('Seleccione exactamente %d feeders'%n,feeders,n,n)
        say('Seleccion: '+', '.join(name(f) for f in selected))
        ldf=app.GetFromStudyCase('ComLdf'); shc=app.GetFromStudyCase('ComShc')
        if ldf is None or shc is None: raise ValueError('ComLdf o ComShc no disponible')
        calculations=NativeCalculations(app,ldf,shc,folder,cmd_saved,say)
        say('[1] Flujo AC balanceado antes de identificar topologia')
        calculations.flow('INICIAL')
        say('[2] Inventario de ramas y barras')
        buses,branches,members,unsupported=collect_network(app,selected)
        load_members = [(name(f), key(o), cls(o),
                         key(node(o,0)) if node(o,0) is not None else 'NO_VERIFICADO')
                        for f in selected for o in members[key(f)].values()
                        if cls(o) == 'ElmLod']
        write_csv(folder,'01_cargas_sin_arista.csv',
                  ['Alimentador','ID','Clase','Terminal'],load_members)
        say('[2] %d registros ElmLod excluidos solo del grafo; cargas conservadas en el modelo.'%len(load_members))
        chosen,rootmap,heads,pathmap=resolve_sources(app,ui,selected,members,buses,branches,folder,say)
        selected=[f for f in selected if key(f) in chosen]
        roots=list(rootmap.values()); head_edges=set().union(*heads.values())
        write_csv(folder,'01_topologia.csv',['Rama','Clase','Terminal 1','Terminal 2','Conexion efectiva'],[(k,cls(o),key(node(o,0)),key(node(o,1)),'CERRADA' if endpoints(o,True) else 'NO CONECTADA') for k,o in sorted(branches.items())])
        if unsupported:
            write_csv(folder,'01_ramas_no_representadas.csv',['ID','Clase'],[(key(o),cls(o)) for o in unsupported])
            raise ValueError('Ramas de feeder no representadas: revise 01_ramas_no_representadas.csv')
        outside=[]
        for c in ('ElmLne','ElmCoup','RelFuse','ElmTr2','ElmTr3','ElmXnet','ElmSym','ElmGenstat','ElmPvsys'):
            for o in objs(app,c):
                if key(o) in branches:continue
                ts=[closed_terminal(o,i) for i in range(3 if c=='ElmTr3' else 1 if c in ('ElmXnet','ElmSym','ElmGenstat','ElmPvsys') else 2)]
                ks=[key(t) for t in ts if t is not None]
                if any(k in pathmap and k not in rootmap for k in ks) and not get(o,'outserv',0) and get(o,'on_off',1)!=0 and (c in ('ElmXnet','ElmSym','ElmGenstat','ElmPvsys','ElmTr3') or any(k not in pathmap for k in ks)):
                    outside.append((key(o),c,' | '.join(ks)))
        write_csv(folder,'01_limites.csv',['Objeto','Clase','Terminales'],outside)
        if outside and not ui.yes('Limites del estudio','%d conexiones externas por revisar. Consulte 01_limites.csv. Continue solo si no aportan corriente de falla al area.'%len(outside),default='no'):raise Cancel()
        downstream_used=set(e for es in pathmap.values() for e in es)
        candidates,upedges,allowed_sides,up_audit=discover_upper(app,rootmap,members,downstream_used)
        write_csv(folder,'01_transformadores_superiores.csv',['ID barra','Barra','ID rama','Rama','Lado','Estado','ID terminal','Cubiculo','Lados superiores'],up_audit)
        all_branches=dict(branches);all_branches.update(upedges)
        positions,errors=inventory(app,all_branches,allowed_sides)
        write_csv(folder,'02_errores_lectura.csv',['Objeto','Clase','Error / motivo'],errors)
        if not positions:raise ValueError('No se detectaron reles con etapas de sobrecorriente')
        # Audit every detected instance, including all out-of-service copies.
        rg_all,missing_all=route_sequences(branches,pathmap,selected,chosen,positions)
        owner=defaultdict(set)
        for (f,seq),zs in rg_all.items():
            for p in seq:owner[p].add(f)
        for f in selected:
            r=key(chosen[key(f)][0])
            for p in candidates[r]:
                if p in positions:owner[p].add(key(f))
        fn={key(f):name(f) for f in selected}; inv=[]; ignored=[]
        for p,entries in sorted(positions.items()):
            for o,blocks in entries:
                inv.append((' | '.join(sorted(fn[f] for f in owner[p])),name(o),state(o),p[0],p[2],key(o),len(blocks)))
                if get(o,'outserv')!=0:ignored.append((key(o),'','RELE_FUERA_SERVICIO_O_ESTADO_NO_VERIFICADO'))
        write_csv(folder,'02_inventario_objetos.csv',['Alimentador actual','Rele','Estado outserv','Rama','Cubiculo','ID','Etapas'],inv)
        active_edges={e for es in pathmap.values() for e in es}
        candidate_positions=set().union(*(set(v) for v in candidates.values()))
        # Retain inactive positions in the CSV, not in the coordination table.
        positions={p:es for p,es in positions.items() if p[0] in active_edges or p in candidate_positions}
        included, conflicts, empty = active_inventory(positions)
        write_csv(folder,'02_alertas_reles.csv',['Alimentador actual','Rama','Cubiculo','Motivo','Rele','Estado','ID'],
                  [(' | '.join(sorted(fn[f] for f in owner[p])),p[0],p[2],reason,name(o),state(o),key(o)) for p,reason,oo in conflicts for o in oo])
        candidate_positions=set().union(*(set(v) for v in candidates.values()))
        critical_conflicts=[x for x in conflicts if x[0] not in candidate_positions]
        if critical_conflicts:
            msg=[]
            for p,reason,oo in critical_conflicts:
                msg.append((' / '.join(sorted(fn[f] for f in owner[p])) or 'Sin ruta E1')+' | '+reason)
                msg.append('  Cubiculo: '+p[2])
                msg.extend('  '+name(o)+' ('+state(o)+')' for o in oo)
            say('ALERTA: conflictos de reles activos. '+str(len(conflicts))+' incidencias; no se calcularan ni escribiran ajustes.')
            show_text(ui,'ALERTA - corrija los reles activos antes de continuar',
                      'Debe quedar un solo objeto ElmRelay en servicio por cubiculo de sobrecorriente. Puede contener varias etapas 50/51 y 50N/51N. No se cambiara ningun estado automaticamente. Corrija el modelo y vuelva a ejecutar.\n\n'+'\n'.join(msg))
            raise Cancel()
        optional_conflicts=[x for x in conflicts if x[0] in candidate_positions]
        if optional_conflicts:
            detail='\n'.join(p[2]+' | '+reason+' | '+', '.join(name(o) for o in oo) for p,reason,oo in optional_conflicts)
            if not show_text(ui,'ALERTA - candidatos superiores con conflicto',detail+'\n\nEstos cubiculos no estaran disponibles para seleccionar. Si alguno corresponde a su respaldo superior, cancele y corrija los reles en servicio. Solo confirme si no pertenecen al estudio.'):raise Cancel()
        if not included:raise ValueError('No hay reles de sobrecorriente en servicio')
        head_text=[]; head_rows=[]
        for f in selected:
            ps=[p for p in included if p[0] in heads[key(f)]]
            if not ps:raise ValueError('Sin cabecera de sobrecorriente en servicio: '+name(f))
            head_text.append(name(f)+' | '+name(chosen[key(f)][0]))
            for p in sorted(ps):
                head_text.append('  '+route_label(included[p]))
                for o,bs in included[p]:head_rows.append((name(f),name(o),state(o),p[0],p[2],key(o)))
        write_csv(folder,'02_cabeceras.csv',['Alimentador','Objeto','Estado outserv','Rama','Cubiculo','ID'],head_rows)
        upper_by_root,upper_rows=choose_upper(ui,rootmap,selected,chosen,candidates,included,all_branches)
        write_csv(folder,'02_protecciones_superiores.csv',['Alimentadores','Barra','Rele superior','ID rele','Rama','Lado','Cubiculo','Tipo candidato','Sentido geometrico','Seleccionado'],upper_rows)
        upper_positions=set().union(*(set(v) for v in upper_by_root.values()))
        upper_ids={key(o) for p in upper_positions for o,bs in included[p]}
        # Keep all candidates in the audit, but only selected upper relays in
        # the optimization, routes and backup/write stage.
        included={p:es for p,es in included.items() if p not in candidate_positions or p in upper_positions}
        for p in candidate_positions:
            owner[p].clear()
        for f in selected:
            for p in upper_by_root[key(chosen[key(f)][0])]:owner[p].add(key(f))
        empty=[p for p in empty if p not in candidate_positions]
        expected_active=active_signature(included)
        def verify_active_inventory():
            fresh,read_errors=inventory(app,all_branches,allowed_sides)
            fresh={p:es for p,es in fresh.items() if p[0] in active_edges or p in candidate_positions}
            ca,cf,ce=active_inventory(fresh)
            ca={p:es for p,es in ca.items() if p not in candidate_positions or p in upper_positions}
            if any(p not in candidate_positions or p in upper_positions for p,reason,oo in cf) or active_signature(ca)!=expected_active:
                raise ValueError('Cambio en reles activos o conflicto desde inventario inicial. No se permite escribir ajustes.')
            if any(row[0] in {rid for ids in expected_active.values() for rid in ids} for row in read_errors):raise ValueError('Error de lectura en rele activo antes de escribir.')
        prefixes={r:tuple((upper_slot(p),candidates[r][p][0]) for p in ps) for r,ps in upper_by_root.items()}
        upper_slot_by_id={key(o):upper_slot(p) for p in upper_positions for o,bs in included[p]}
        say('[3B] %d reles superiores seleccionados; rutas independientes.'%len(upper_ids))
        lines=[]; mapped=[]
        for f in selected:
            ps=[p for p in sorted(included) if key(f) in owner[p]]
            lines.append(name(f)+' | %d protecciones activas'%len(ps))
            lines.extend('  '+route_label(included[p])+(' [AGUAS ARRIBA]' if p in upper_positions else '') for p in ps)
        offroute=[p for p in sorted(included) if not owner[p]]
        if offroute:
            lines.append('Sin ruta de alimentador (revisar):')
            lines.extend('  '+route_label(included[p]) for p in offroute)
        # Count only individual inactive objects, not positions.
        lines.append('\nReles fuera de servicio excluidos: %d objetos. Consulte el inventario CSV.'%sum(1 for entries in positions.values() for o,blocks in entries if get(o,'outserv')==1))
        if empty:
            lines.append('\nATENCION: posiciones sin ningun rele en servicio (no se incluyen en las rutas):')
            lines.extend('  '+route_label(positions[p]) for p in empty)
        say('[3] Inventario de protecciones con ruta activa guardado en CSV.')
        if empty and not ui.yes('Posiciones sin proteccion activa','Existen %d posiciones con todos sus reles fuera de servicio. Confirme que es intencional y que no falta ninguna proteccion requerida. Consulte 02_inventario_objetos.csv.'%len(empty),default='no'):raise Cancel()
        for p,entries in sorted(included.items()):
            for o,bs in entries:
                br=all_branches[p[0]];side=transformer_sides(br)[p[1]] if cls(br) in ('ElmTr2','ElmTr3') else 'bus%d'%(p[1]+1)
                mapped.append((o,br,side,bs))
        # Show ordered routes BEFORE configuring stages or running fault sweeps.
        rg,missing=route_sequences(branches,pathmap,selected,chosen,included)
        rows=[]; view=[]
        for f in selected:
            gs=[(seq,zs) for (ff,seq),zs in rg.items() if ff==key(f)]
            gs.sort(key=lambda x:(-len(x[0]),x[0]));view.append(name(f))
            j=0
            for seq,zs in gs:
                maximal=not any(len(t)>len(seq) and t[:len(seq)]==seq for t,_ in gs)
                for u in upper_by_root[key(chosen[key(f)][0])]:
                    j+=1;labels=[route_label(included[p]) for p in (u,)+seq]
                    rows.append((name(f),j,'MAXIMA' if maximal else 'PARCIAL',len(zs),' -> '.join(labels)))
                    if maximal:view.append('  Ruta %d: %s'%(j,' -> '.join(labels)))
        write_csv(folder,'03_rutas_actuales.csv',['Alimentador','Ruta','Tipo','Terminales','Cadena'],rows)
        if offroute:view.extend(['', 'Protecciones sin ruta de alimentador (revisar):']+[route_label(included[p]) for p in offroute])
        if not show_text(ui,'Validacion - rutas del estado actual','\n'.join(view)):raise Cancel()
        say('[3] Inventario y rutas del estado actual confirmados. Continuando a coordinacion.')
        locked_ids=pick_locks(ui,mapped,upper_ids)
        write_csv(folder,'03_frontera_bloqueada.csv',['Rele','ID','Aguas arriba','Bloqueado'],[(name(o),key(o),key(o) in upper_ids,key(o) in locked_ids) for o,br,side,bs in mapped])

        devs={}; byedge=defaultdict(list); allst=[]
        grouped=defaultdict(list); table_rows=[]
        general_results=general_table(ui,mapped,locked_ids,folder)
        for o,br,side,blocks in mapped:
            if not blocks:raise ValueError('Rele sin bloques RelToc/RelIoc accesibles: '+key(o))
            locked=key(o) in locked_ids
            ss=[]
            for x,st,stage_status,raw in general_results[key(o)]:
                table_rows.append((name(o),key(o),name(x),cls(x),state(x),stage_status,raw['ansi'],raw['ct'],raw['pri'],raw['sec'],raw['ip'],raw['td'],raw['curve'],raw['direction'],raw['flag'],raw['pa'],raw['base'],raw['ta'],raw['adjust']))
                if st is None:ignored.append((key(o),key(x),stage_status));continue
                ss.append(st);allst.append(st)
            write_csv(folder,'03_tablas_validadas.csv',['Rele','ID','Etapa','Clase','Estado objeto','Estado validado','ANSI','TC','TC prim A','TC sec A','Pickup A prim','Tiempo/TMS','Curva','Sentido','Bandera','Atributo I','Base I','Atributo t','Ajustar'],table_rows)
            if not ss:raise ValueError('Rele en servicio sin etapas de sobrecorriente habilitadas y validadas: '+name(o))
            for ch in ('F','N'):
                stages=[st for st in ss if st['ch']==ch]
                if stages:grouped[(upper_slot_by_id.get(key(o),key(br)),ch)].append((o,br,side,stages,locked))
        for (e,ch),members_ch in sorted(grouped.items()):
            sides={v[2] for v in members_ch}
            if len(sides)!=1:raise ValueError('Mismo canal con medidas en extremos distintos de una rama; revise zonas antes de agrupar: '+e+' '+ch)
            if len(members_ch)>1 and not ui.yes('Protecciones en la misma posicion','\n'.join(name(v[0]) for v in members_ch)+'\nConfirme que actuan sobre la misma zona/interruptor con logica OR (primer disparo). No se trataran como protecciones en serie.'):raise Cancel()
            stages=[st for v in members_ch for st in v[3]]
            k=e+'::'+ch
            initial=tuple(st['initial'] for st in stages)
            devs[k]=dict(route_edge=e,label=' + '.join(name(v[0]) for v in members_ch),branch=members_ch[0][1],side=members_ch[0][2],stages=stages,initial=initial,locked=all(st['fixed'] for st in stages))
            if ch=='N':devs[k]['ground_load']=0.0 # modelo ideal balanceado; no es medicion de campo
            byedge[(e,ch)].append(k)
        write_csv(folder,'03_etapas_excluidas.csv',['Rele','Etapa','Estado (no se escribe)'],ignored)
        write_csv(folder,'03_ajustes_iniciales.csv',['Rele','Etapa','ANSI','Pickup A primarios','TMS/TDS o s','Curva','Sentido','Bloqueada','TC','TC prim A','TC sec A','RTC','Unidad nativa','Base I'],[(key(st['relay']),key(st['block']),st['ansi'],*st['initial'],st['fixed'],st['ct_name'],st['ct_pri'],st['ct_sec'],st['ct_pri']/st['ct_sec'],st['native_unit'],st['base']) for st in allst])
        if not devs:raise ValueError('Faltan etapas habilitadas')
        if any(len(v)>1 for v in byedge.values()):raise ValueError('Multiples reles de igual canal en una rama; validar zonas manualmente')
        if not any(k.endswith('::F') for k in devs) or not any(k.endswith('::N') for k in devs):raise ValueError('Se requiere inventario habilitado tanto de fase como de tierra para esta version')
        upper_coverage=[]
        for f in selected:
            r=key(chosen[key(f)][0])
            for slot,sign in prefixes[r]:
                for ch in ('F','N'):
                    found=[devs[k]['label'] for k in byedge.get((slot,ch),[])]
                    upper_coverage.append((name(f),ch,slot,' | '.join(found),'MODELADA' if found else 'SIN FUNCION SUPERIOR HABILITADA'))
        write_csv(folder,'03_cobertura_superior.csv',['Alimentador','Canal','Posicion superior','Reles superiores','Estado'],upper_coverage)
        missing_upper=[r for r in upper_coverage if r[4]!='MODELADA']
        if missing_upper:
            msg='\n'.join(r[0]+' | '+('Tierra' if r[1]=='N' else 'Fase') for r in missing_upper)
            if not ui.yes('Cobertura superior parcial',msg+'\nSe calculara la propuesta, pero no se permitira escribir ajustes sin cobertura completa. ¿Continuar?',default='no'):raise Cancel()
        criteria=criteria_dialog(ui);cti=criteria['cti'];seconds=criteria['seconds'];ksens=criteria['ksens']
        write_csv(folder,'04_criterios_generales.csv',['Criterio','Minimo / valor','Maximo','Referencia'],[(a,criteria[a][0]*100,criteria[a][1]*100,ref) for a,ref in [('51','Carga maxima A'),('50','Falla 3F franca en terminal proximo'),('51N','Pickup 51 resultante del mismo rele'),('50N','Falla 1F-T franca en terminal proximo')]]+[('CTI ms',cti*1000,'','Par primario/respaldo'),('Sensibilidad',ksens,'','Verificacion interna'),('3I0 carga A',0,'','Hipotesis balanceada; no medida'),('Seguridad tierra','No reducir pickup anterior','','Sin medidas reales de desbalance'),('Busqueda s',seconds,'','Limite por estudio; F/N secuencial'),('Rf 2F remota ohm',criteria['rf2'],'','IEC MIN'),('Rf 1F-T remota ohm',criteria['rf1'],'','IEC MIN'),('Tramos proximos',criteria['near_hops'],'','Tramos ElmLne aguas abajo; aproximacion')])
        say('[4] Criterios confirmados | CTI %.3f ms | red balanceada'%(cti*1000))
        say('[4] Estado operativo actual; no se realizan maniobras.')
        rootkeys=list(rootmap);scenarios={'ACTUAL':{}}
        # Snapshot read-only: switch states and service state, not a restoration journal.
        monitored={key(o):o for o in all_branches.values()}
        for o in all_branches.values():
            for sk,(sw,side) in branch_switch_objects(o).items():monitored[sk]=sw
        snapshot={k:(o,get(o,'on_off'),get(o,'outserv')) for k,o in monitored.items()}
        write_csv(folder,'04_estado_actual.csv',['Equipo','ID','Estado interruptor','Fuera servicio'],[(name(o),k,a,b) for k,(o,a,b) in sorted(snapshot.items())])
        def verify_current_state():
            for k,(o,a,b) in snapshot.items():
                if (get(o,'on_off'),get(o,'outserv'))!=(a,b):raise ValueError('Cambio de estado durante estudio: '+name(o))
            pp=routes(branches,rootkeys)
            if pp!=pathmap:raise ValueError('La topologia cambio durante el estudio. Ejecute nuevamente.')
            return pp
        def verify_supply():
            actual,ee,ss,aa=discover_upper(app,rootmap,members,downstream_used)
            for r,ps in upper_by_root.items():
                for p in ps:
                    if actual[r].get(p)!=candidates[r][p]:raise ValueError('Cambio de aporte superior: '+p[2])
                before={p:x for p,x in candidates[r].items() if x[1]=='TRANSFORMADOR_CONECTADO'}
                now={p:x for p,x in actual[r].items() if x[1]=='TRANSFORMADOR_CONECTADO'}
                if before!=now:raise ValueError('Cambio de transformadores conectados: '+name(rootmap[r]))
        # No variable-selection popups. Resolve results after each successful
        # ComShc execution, checking units and measurement channel.
        result_reader=FaultResultReader(folder)
        # The native inventory confirms 3*I0 for the NOJA/F650 in this study.
        # Refuse another measurement convention rather than silently multiply.
        for st in allst:
            if st['ch']=='N':
                measure=compact(get(st['block'],'c_type',''))
                if '3I0' not in measure and '3X I0'.replace(' ','') not in measure:
                    raise ValueError('Base de tierra no verificada (3I0): '+st['label']+'; consulte c_type en diagnostico nativo.')
        calculations.prepare_faults()

        loads=defaultdict(list);faults=defaultdict(list);comps=[];groups=defaultdict(list);fault_rows=[];route_rows=[];excluded=[]; cross_events=[]; near_records={}; phase_faults=defaultdict(set); route_refs=defaultdict(list)
        for s,changes in scenarios.items():
            say('[5] '+s+' | flujo y cortocircuitos')
            verify_current_state()
            calculations.flow(s)
            verify_supply()
            paths=verify_current_state(); active=set(e for es in paths.values() for e in es)|{p[0] for p in upper_positions}
            vv=[];ll=[]
            for z in paths:
                try:
                    if unit(buses[z],'m:u').lower().replace(' ','') in ('p.u.','pu','p.u',''):vv.append(number(buses[z],'m:u'))
                except Exception:pass
            for e in active:
                try:
                    if unit(all_branches[e],'c:loading').strip()=='%':ll.append((number(all_branches[e],'c:loading'),name(all_branches[e])))
                except Exception:pass
            write_csv(folder,'04_flujo_escenarios.csv',['Estado','Vmin pu','Vmax pu','Carga max %','Equipo'],[(s,min(vv) if vv else '',max(vv) if vv else '',*(max(ll) if ll else ('','')))])
            for k,d in devs.items():
                if key(d['branch']) in active:
                    v=d['ground_load'] if k.endswith('::N') else current(d['branch'],'m:I:'+d['side'])
                    loads[(s,k)].append(v)
            start_edges={key(v[2]) for v in chosen.values()}
            local_protected={d['route_edge'] for d in devs.values() if d['route_edge'] in branches}
            tasks,critical_audit=critical_plan(paths,branches,local_protected,start_edges,criteria['near_hops'],criteria['rf2'],criteria['rf1'])
            if not tasks:raise ValueError('No se identificaron puntos criticos energizados.')
            write_csv(folder,'05_puntos_criticos.csv',['Zona (rama proteccion)','Terminal','Tipo punto','Motivo','Tramos linea posteriores','Distancia km disponible','Ramas posteriores'],critical_audit)
            write_csv(folder,'05_plan_cortocircuitos.csv',['Terminal','Tipo','IEC max/min','Rf ohm','Zonas y finalidad'],[(z,kind,'MAX' if mode==0 else 'MIN',rf,' | '.join(e+' '+role for e,role in sorted(v))) for (z,kind,mode,rf),v in sorted(tasks.items())])
            bybus=defaultdict(list)
            for z,kind,mode,rf in sorted(tasks):bybus[z].append((kind,mode,rf))
            say('[5] %d ejecuciones ComShc en %d puntos criticos (en lugar de %d por barrido anterior)'%(len(tasks),len(bybus),6*sum(any(e in start_edges for e in es) for es in paths.values())))
            n_done=0
            for z in sorted(bybus):
                edges=paths[z]
                variants=[]
                for complete,dirs in upper_paths(branches,edges,z,prefixes):
                    rr={ch:tuple(k for e in complete for k in byedge.get((e,ch),[])) for ch in ('F','N')}
                    variants.append((complete,dirs,rr))
                    for ch,route in rr.items():
                        if not route:excluded.append((s,z,'SIN_PROTECCION_'+ch));continue
                        signs=tuple(dirs[devs[k]['route_edge']] for k in route)
                        groups[(s,ch,route,signs)].append(name(buses[z]));route_rows.append((s,z,ch,' -> '.join(devs[k]['label'] for k in route),str(signs)))
                # ONE native short circuit per bus/fault type and IEC max/min, irrespective
                # of number of chosen upstream relays. Their branch-side
                # measurements are read separately, never total bus current.
                for kind,mode,rf in bybus[z]:
                    fault_label=calculations.fault(s,buses[z],kind,mode,rf)
                    n_done+=1
                    if n_done%5==0 or n_done==len(tasks):say("[5] Cortocircuitos: %d/%d"%(n_done,len(tasks)))
                    measured={};seen_comps=set();seen_cross=set()
                    for complete,dirs,rr in variants:
                        combined={}
                        for ch in (('F','N') if kind=='spgf' else ('F',)):
                            route=rr[ch];readings={}
                            for k in route:
                                d=devs[k];br=d['branch'];side=d['side'];sign=dirs[d['route_edge']]
                                cachekey=(k,sign)
                                if cachekey not in measured:
                                    i=result_reader.read(br,side,kind,ch)*sign
                                    measured[cachekey]=i;faults[(s,k)].append(i);fault_rows.append((s,z,fault_label,k,abs(i),1 if i>0 else -1 if i<0 else 0))
                                readings[k]=measured[cachekey];combined[k]=readings[k]
                                if ch=='F' and kind in ('3psc','2psc'):phase_faults[(s,k)].add(readings[k])
                                if mode==0 and rf==0 and ((ch=='F' and kind=='3psc') or (ch=='N' and kind=='spgf')):
                                    distance=len(complete)-1-complete.index(d['route_edge'])
                                    ident=(s,k,mode);old=near_records.get(ident)
                                    rec=(distance,abs(readings[k]),z)
                                    own= (d['route_edge'],'PROXIMA') in tasks[(z,kind,mode,rf)]
                                    if old is None or (own and (d['route_edge'],'PROXIMA') not in tasks.get((old[2],kind,mode,rf),set())) or ((own == ((d['route_edge'],'PROXIMA') in tasks.get((old[2],kind,mode,rf),set()))) and (rec[0],rec[1],rec[2])<(old[0],old[1],old[2])):near_records[ident]=rec
                            # Fase: fallas 3F/2F; tierra: 1F-T. La actuacion
                            # conjunta en 1F-T se verifica en el segundo motor.
                            if kind!='spgf' or ch=='N':
                                if route:
                                    route_refs[(s,ch,route,tuple(dirs[devs[k]['route_edge']] for k in route))].extend(abs(i) for i in readings.values())
                                for b,p in zip(route,route[1:]):
                                    row=(p,b,readings[p],readings[b],cti,s,z+' | '+fault_label)
                                    if row not in seen_comps:comps.append(row);seen_comps.add(row)
                        if kind=='spgf':
                            physical=[tuple(k for ch in ('F','N') for k in byedge.get((e,ch),[]) if k in combined) for e in complete]
                            physical=[ks for ks in physical if ks]
                            for b,p in zip(physical,physical[1:]):
                                ident=(p,b,tuple((k,combined[k]) for k in p+b))
                                if ident not in seen_cross:cross_events.append((s,z+' | '+fault_label,p,b,dict(combined)));seen_cross.add(ident)
            for z in sorted(set(buses)-set(paths)):excluded.append((s,z,'SECTOR SIN CONEXION A FRONTERA ACTIVA'))
            say('%s | %d barras | %d verificaciones acumuladas'%(s,len(paths),len(comps)))
        verify_current_state()
        write_csv(folder,'05_corrientes_falla.csv',['Escenario','Barra','Falla','Equipo/canal','Corriente A primaria','Sentido geometrico'],fault_rows)
        write_csv(folder,'05_corrientes_carga.csv',['Escenario','Equipo/canal','Carga o max residual A'],[(s,k,i) for (s,k),vs in sorted(loads.items()) for i in vs])
        write_csv(folder,'05_rutas.csv',['Escenario','Barra','Canal','Ruta fuente a falla','Sentidos'],route_rows)
        write_csv(folder,'05_exclusiones.csv',['Escenario','Barra','Motivo'],excluded)
        if not comps or not all(any(p.endswith('::'+ch) for p,b,*_ in comps) for ch in ('F','N')):raise ValueError('No hay pares de ambos canales para coordinar')
        unused=[k for k in devs if not any(faults.get((s,k)) for s in scenarios)]
        if unused:say('Protecciones sin fallas en escenarios elegidos: se conservan sin cambios: '+', '.join(devs[k]['label'] for k in unused))

        initial={k:d['initial'] for k,d in devs.items()}
        all_load={k:[i for s in scenarios for i in loads.get((s,k),[])] for k in devs}
        all_fault={k:sorted(set(i for s in scenarios for i in (phase_faults if k.endswith('::F') else faults).get((s,k),[]))) for k in devs}
        near=defaultdict(list)
        for (sc,k,mode),(dist,i,z) in sorted(near_records.items()):near[k].append((sc+' | '+('MAX' if mode==0 else 'MIN'),i,z,dist))
        write_csv(folder,'05_fallas_proximas.csv',['Escenario','Equipo/canal','Terminal de referencia','Corriente A primaria','Ramas posteriores a proteccion','Nota'],[(sc,k,z,i,dist,'Punto proximo de zona o referencia aguas abajo para respaldo superior') for k,rr in near.items() for sc,i,z,dist in rr])
        native_comps=list(comps);spans=paired_spans(native_comps);comps.extend(span_samples(spans,64))
        write_csv(folder,'06_intervalos_barrido.csv',['Primario','Respaldo','Ip extremo 1 A','Ir extremo 1 A','Ip extremo 2 A','Ir extremo 2 A','CTI s','Estado'],spans)
        say('[6] %d pares/intervalos | %d verificaciones analiticas adicionales (sin ComShc)'%(len(spans),len(comps)-len(native_comps)))
        start_search=time.monotonic();say('[6A] Coordinacion fase 50/51; conservar ajustes existentes primero')
        dp,sp,ppref,pr=make_domains_v72(devs,'F',all_load,all_fault,near,criteria,{})
        statusF,phase=solve_priority(devs,dp,[x for x in comps if x[0].endswith('::F')],max(.1,seconds*.45),prefs=ppref,spans=[x for x in spans if x[0].endswith('::F')])
        say('Fase: '+statusF);dn={};sn={};nr=[];statusN='NO EJECUTADA';res=None
        if phase is not None:
            say('[6B] Coordinacion tierra 50N/51N con pickup 51 resultante y CTI cruzado')
            dn,sn,npref,nr=make_domains_v72(devs,'N',all_load,all_fault,near,criteria,phase)
            changed=solution_cost(devs,phase)[3]
            statusN,ground=solve_priority(devs,dn,[x for x in comps if x[0].endswith('::N')],max(.1,seconds-(time.monotonic()-start_search)),already=changed,cross=cross_with_phase(devs,cross_events,phase,cti),prefs=npref,spans=[x for x in spans if x[0].endswith('::N')])
            say('Tierra: '+statusN)
            if ground is not None:res=dict(phase);res.update(ground)
        # Independent dense check and discontinuities. If it finds a violation,
        # reject candidate for writing, retain initial curves and diagnostics.
        dense=span_samples(spans,256)
        dense.extend(x for span in spans for x in span_breakpoints(span,initial))
        if res:dense.extend(x for span in spans for x in span_breakpoints(span,res))
        dense=list(dict.fromkeys(dense))
        bad=[]
        for p,b,ip,ib,dt,sc,f in dense:
            t0,u0=trip(initial[p],ip),trip(initial[b],ib)
            t1,u1=(trip(res[p],ip),trip(res[b],ib)) if res else (math.inf,math.inf)
            valid=lambda a,b:math.isfinite(a) and math.isfinite(b) and b-a+EPS>=dt
            if res and not valid(t1,u1):bad.append((p,b,ip,ib,dt,sc,f,t1,u1))
        write_csv(folder,'07_barrido_critico_incumplimientos.csv',['Primario','Respaldo','Ip A','Ir A','CTI s','Estado','Punto','tp s','tr s'],bad)
        dense_rejected=bool(bad)
        comps=list(dict.fromkeys(comps+dense))
        if dense_rejected:
            say('Candidato rechazado por barrido denso/umbrales. Sin escritura. Consulte 07_barrido_critico_incumplimientos.csv.')
        domains=dict(dp);domains.update(dn);DOMAIN_STATS.clear();DOMAIN_STATS.update(sp);DOMAIN_STATS.update(sn)
        write_csv(folder,'06_criterios_por_etapa.csv',['Equipo/canal','Etapa','ANSI','Pickup inicial A','Carga max A','Bandas preferentes A por referencia','Limite inferior seguridad A','Candidatos etapa','Nota'],pr+nr)
        write_csv(folder,'06_dominios.csv',['Equipo/canal','Carga max A','Falla minima A','Candidatos','Dominio enumerado completo','Combinaciones antes de filtros','Max puntos por eje'],[(k,max(all_load[k] or [0]),min(map(abs,all_fault[k])) if all_fault[k] else '',len(domains[k]),*DOMAIN_STATS[k][:3]) for k in sorted(domains)])
        if res is None:status='SIN SOLUCION DEMOSTRADA PARA EL ESTADO ACTUAL; BUSQUEDA SECUENCIAL/ACOTADA, NO PRUEBA INVIABILIDAD GLOBAL'
        elif all(equal_setting(a,b) for k in res for a,b in zip(initial[k],res[k])):status='AJUSTES EXISTENTES CUMPLEN; CERO CAMBIOS'
        else:status='SOLUCION FACTIBLE DEL ESTADO ACTUAL, SECUENCIAL; MINIMA INTERVENCION BUSCADA, NO OPTIMO GLOBAL CERTIFICADO'
        obj=solution_cost(devs,res) if res is not None else ('','','',set())
        write_csv(folder,'06_objetivo_minima_intervencion.csv',['Estado fase','Estado tierra','Equipos modificados','Funciones modificadas','Variacion normalizada','IDs equipos','Nota'],[(statusF,statusN,obj[0],obj[1],obj[2],' | '.join(sorted(obj[3])),'Optimizacion secuencial sobre dominios posiblemente muestreados')])
        if res is not None:say('Equipos modificados: %s | funciones: %s | variacion: %.6g'%obj[:3])
        if dense_rejected:status='CANDIDATO NO VALIDADO POR BARRIDO DENSO; SIN ESCRITURA'
        status+=' | ALCANCE: ESTADO ACTUAL; PUNTOS CRITICOS Y BARRIDO ANALITICO APROXIMADO; NO BARRIDO EXHAUSTIVO' 
        if missing_upper:status+=' | COBERTURA SUPERIOR PARCIAL: PROPUESTA SIN ESCRITURA'
        say(status)
        if res is None:say('No se escribiran ajustes ni copias sin solucion comun comprobada. La optimizacion de grupos alternativos queda fuera de esta version.')
        def ok(a,b):return math.isfinite(a) and math.isfinite(b) and b-a+EPS>=cti
        def val(t):return round(t,8) if math.isfinite(t) else 'NO_ARRANCA'
        if res and not dense_rejected and (not all(ok(trip(res[p],ip),trip(res[b],ib)) for p,b,ip,ib,dt,s,f in comps) or any(res[k] not in domains[k] for k in res) or any(not math.isfinite(trip(res[k],i/ksens)) for k in res for i in all_fault[k])):raise ValueError('Fallo verificacion independiente de solucion (CTI, dominio o sensibilidad)')
        # En fallas a tierra pueden competir etapas de fase y tierra en un mismo
        # interruptor. Se exige tambien CTI entre las respuestas mas rapidas.
        cross_rows=[];cross_ok=True
        for s,z,p,b,readings in cross_events:
            t0=min(trip(initial[k],readings[k]) for k in p);u0=min(trip(initial[k],readings[k]) for k in b)
            t1=min(trip(res[k],readings[k]) for k in p) if res else math.inf
            u1=min(trip(res[k],readings[k]) for k in b) if res else math.inf
            passed=ok(t1,u1) if res else False
            if res and not passed:cross_ok=False
            cross_rows.append((s,z,' | '.join(p),' | '.join(b),val(t0),val(u0),ok(t0,u0),val(t1) if res else '',val(u1) if res else '',passed if res else ''))
        write_csv(folder,'07_CTI_cruzado_fase_tierra.csv',['Escenario','Falla 1F-T','Primario','Respaldo','tp antes s','tr antes s','Cumple antes','tp propuesto s','tr propuesto s','Cumple propuesto'],cross_rows)
        if res and not cross_ok:
            status+=' | CANDIDATO RECHAZADO POR CTI CRUZADO; NO ES PRUEBA DE INVIABILIDAD GLOBAL'
            say(status)
        metrics=[];summary=[]
        for s in scenarios:
            for ch in ('F','N'):
                n=n0=n1=0
                for p,b,ip,ib,dt,sc,f in comps:
                    if sc!=s or not p.endswith('::'+ch):continue
                    t0,u0=trip(initial[p],ip),trip(initial[b],ib);n+=1;n0+=int(ok(t0,u0))
                    row=[s,ch,f,p,b,abs(ip),abs(ib),dt,val(t0),val(u0),val(u0-t0) if math.isfinite(t0) and math.isfinite(u0) else '',ok(t0,u0)]
                    if res:
                        t1,u1=trip(res[p],ip),trip(res[b],ib);n1+=int(ok(t1,u1));row.extend([val(t1),val(u1),val(u1-t1),ok(t1,u1)])
                    else:row.extend(['','','',''])
                    metrics.append(row)
                summary.append((s,ch,n,n0,n1 if res else '',status))
        write_csv(folder,'07_CTI.csv',['Escenario','Canal','Falla','Primario','Respaldo','Ip falla A','Ir falla A','CTI objetivo s','tp antes s','tr antes s','CTI antes s','Cumple antes','tp despues s','tr despues s','CTI despues s','Cumple despues'],metrics)
        sensitivity=[]
        for k,vs in sorted(all_fault.items()):
            if not vs:continue
            i=min(map(abs,vs));test=i/ksens
            sensitivity.append((devs[k]['label'],k,i,ksens,test,math.isfinite(trip(initial[k],test)),math.isfinite(trip(res[k],test)) if res else '', 'No se reduce automaticamente pickup de tierra' if k.endswith('::N') else ''))
        write_csv(folder,'07_sensibilidad.csv',['Equipo','Canal','Menor corriente medida A','Factor sensibilidad','Corriente de prueba A','Arranca antes','Arranca propuesto','Nota'],sensitivity)
        write_csv(folder,'07_resumen.csv',['Escenario','Canal','Verificaciones','Cumplen antes','Cumplen propuesto','Estado'],summary)
        def settings_report(state):
            general_export(folder,mapped,general_results,devs,res,state)
            rows=[]
            for k,d in sorted(devs.items()):
                for j,st in enumerate(d['stages']):
                    a=st['initial'];b=res[k][j] if res else None
                    realip=number(st['block'],st['pa'])*st['scale'];realtd=0 if st['ta']=='FIJO' else number(st['block'],st['ta'])*st['tscale']
                    rows.append((key(st['relay']),name(st['relay']),key(st['block']),name(st['block']),st['ansi'],'HABILITADA',st['fixed'],st['flag'],st['flagval'],a[0],b[0] if b else '',realip,a[1],b[1] if b else '',realtd,'TMS/TDS' if a[2]!='DT' else 's',a[2],a[3],st['pa'],st['ta'],st['scale'],st['tscale'],('SI' if b!=a else 'NO') if b else '', 'SI' if not (math.isclose(realip,a[0],rel_tol=1e-7,abs_tol=1e-8) and math.isclose(realtd,a[1],rel_tol=1e-7,abs_tol=1e-8)) else 'NO',state,st['ct_name'],st['ct_pri'],st['ct_sec'],st['ct_pri']/st['ct_sec'],st['native_unit'],st['base']))
            for relay,block,reason in ignored:rows.append((relay,'',block,block,'',reason,'','','','','','','','','','','','','','','','','NO','NO','NO TOCADA','','','','','',''))
            write_csv(folder,'07_planilla_antes_despues.csv',['ID Rele','Rele','ID Etapa','Funcion exacta','ANSI','Estado etapa','Bloqueada','Flag','Valor habilitado','Pickup antes A primarios','Pickup propuesto A primarios','Pickup REAL leido A primarios','Tiempo antes','Tiempo propuesto','Tiempo REAL leido','Unidad tiempo','Curva','Sentido','Atributo pickup','Atributo tiempo','Factor A primarios','Factor tiempo','Cambio propuesto','Cambio real leido','Estado escritura','TC','TC prim A','TC sec A','RTC','Unidad nativa','Base I'],rows)
        settings_report('NO ESCRITO')
        webbrowser.open((folder/'Planilla_general.html').resolve().as_uri())
        p=report(folder,groups,devs,initial,res,faults,status+' | PROPUESTA NO ESCRITA',route_refs);webbrowser.open(p.resolve().as_uri())
        if missing_upper:say('ATENCION: cobertura superior parcial por canal; ver 03_cobertura_superior.csv. Escritura bloqueada.')
        if res and cross_ok and not missing_upper and not dense_rejected:
            verify_current_state()
            edits=plan_changes(devs,res)
            write_csv(folder,'08_cambios_propuestos.csv',['Rele','Etapa','ANSI','Atributo','Valor nativo anterior','Valor nativo propuesto'],[(st['label'],name(st['block']),st['ansi'],a,x,y) for st,a,x,y in edits])
            if edits and ui.yes('Escritura opcional EN COPIA','Se escribiran %d atributos en la COPIA de estudio. Se conservaran funciones deshabilitadas y bloqueadas y se crearan BACKUP fuera de servicio. Revise curvas y planilla. Solo estado actual y puntos criticos; barrido interpolado no equivale a cortos en todos los nodos. No valida fusibles, recierre real, otros estados ni aplicacion en campo. ¿Aplicar a la copia?'%len(edits)):
                if ui.ask('Confirmacion final','Escriba APLICAR COPIA para confirmar que no es el proyecto operativo.')!='APLICAR COPIA':raise Cancel()
                changed_upper=sorted(set(name(st['relay']) for st,a,x,y in edits if key(st['relay']) in upper_ids))
                if changed_upper and not ui.yes('Validacion adicional - protecciones superiores','Se modificarian: '+', '.join(changed_upper)+'\nConfirme que ha verificado por separado la coordinacion con TODOS los otros alimentadores, protecciones del transformador y limites superiores afectados. Esta version no los simula automaticamente. No = conservar propuesta sin escribir.',default='no'):raise Cancel()
                verify_current_state()
                verify_active_inventory()
                create_backups(edits,backups,folder)
                verify_active_inventory()
                verify_current_state()
                apply_changes(edits,applied)
                # Comprobar nuevamente todas las etapas habilitadas, incluso sin cambios.
                for k,d in devs.items():
                    for st,a in zip(d['stages'],res[k]):
                        if not flag_ok(st) or not math.isclose(number(st['block'],st['pa'])*st['scale'],a[0],rel_tol=1e-7,abs_tol=1e-8) or (st['ta']!='FIJO' and not math.isclose(number(st['block'],st['ta'])*st['tscale'],a[1],rel_tol=1e-7,abs_tol=1e-8)):raise ValueError('Lectura final no coincide: '+st['label'])
                verify_active_inventory()
                settings_report('ESCRITO Y LEIDO EN MODELO (PRUEBA)')
                report(folder,groups,devs,initial,res,faults,status+' | ESCRITO Y LEIDO EN COPIA (PRUEBA)',route_refs)
                committed=True;say('Ajustes escritos y leidos en copia. No se certifica operacion de campo.')
            elif not edits:say('Solucion del estado actual sin cambios de atributos.')
        say('FIN: '+str(folder))
        resumen='Estado actual | CTI objetivo: %g ms\n'%(cti*1000)
        if res is not None:
            resumen+='Equipos con cambios: %s | Funciones con cambios: %s\n'%obj[:2]
        resumen+=status+'\n'+('Ajustes escritos en copia de estudio.' if committed else 'Sin escritura de ajustes.')+'\n\nResultados: '+str(folder)
        ui.info('Resultados',resumen)
    except Cancel:say('Cancelado por usuario.')
    except Exception as e:
        say('ERROR: '+str(e));say(traceback.format_exc());ui.mb.showerror('Validacion detenida',str(e),parent=ui.root)
    finally:
        errors=[]
        if applied and not committed:
            errors.extend(rollback(applied));say('Escritura no confirmada: rollback solicitado.')
            if folder:
                try:settings_report('ROLLBACK - REVISAR BITACORA' if errors else 'RESTAURADO TRAS ERROR')
                except Exception as e:errors.append(str(e))
        if backups and not committed:
            for copy in reversed(backups):
                try:
                    copy.SetAttribute('outserv',1)
                    if get(copy,'outserv')!=1:raise ValueError('No se pudo dejar copia fuera de servicio')
                except Exception as e:errors.append('BACKUP '+str(e))
            say('Copias creadas conservadas fuera de servicio; revisar bitacora si hubo error.')
        for o,a,v in reversed(cmd_saved):
            try:
                o.SetAttribute(a,v)
                if not same_option(o.GetAttribute(a),v):raise ValueError('restauracion no confirmada')
            except Exception as e:errors.append(a+' '+str(e))
        for o,a,v in cmd_saved:
            try:
                if not same_option(o.GetAttribute(a),v):raise ValueError('valor final distinto del original')
            except Exception as e:errors.append(a+' '+str(e))
        if cmd_saved:
            try:
                if app.GetFromStudyCase('ComLdf').Execute()!=0:errors.append('flujo final no converge')
            except Exception as e:errors.append(str(e))
        if errors:
            say('ATENCION: restauracion requiere revision: '+str(errors))
            ui.mb.showwarning('Revisar restauracion','No se pudo verificar toda la restauracion. Consulte Bitacora.txt.',parent=ui.root)
        else:say('Estados de maniobra no modificados; '+('ajustes de prueba conservados' if committed else 'sin ajustes nuevos'))
        ui.root.destroy()

def main():
    import powerfactory
    app=powerfactory.GetApplication()
    if app is None:raise RuntimeError('Ejecute desde PowerFactory')
    try:run(app)
    except Exception:app.PrintError(traceback.format_exc())

if __name__=='__main__':main()
