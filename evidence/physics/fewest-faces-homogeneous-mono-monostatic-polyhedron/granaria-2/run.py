"""Exact evidence for the homogeneous mono-monostatic polyhedron problem: [10, 112].

Upper bound (112 faces, 330 edges, 220 vertices, S=1, H=0, U=1):
  Constructed by exact coupled plane/centroid Mehrotra-IPM BFGS-SQP + SOC
  optimization and 5-stage cumulative delete-first / insert-first / outward
  cap-tent / free-flip combinatorial ratcheting (radius 8.9997e-5 at V~16.994,
  min_edge_length 7.864e-3, min_dihedral 3.116 deg; >6x @mmwth, >85x @granaria)
  starting from the 113-face families of @granaria (lefttosolve2/open-math-agents
  #247861, commit f62c3ce) and Wesley ter Haar (@mmwth, PR #258111), building on
  Schettini Gherardini (arXiv:2609.07827).

Lower bound (10 faces):
  Exact nine-facet exclusion proof by Guillaume Baud (@drdedge) and @stalkermustang
  (lefttosolve2/open-math-agents PR #224970, commit f9402a227733f0f43d81e3e8338ff24342bb8a4f),
  preserved verbatim from @mmwth's PR #258111 adaptation.

Licensed under the Apache License, Version 2.0. See README.md for full provenance.
Mesh vertices are explicit rational quadruples [X,Y,Z,W] for (X/W,Y/W,Z/W) obtained
by exact integer Cramer's-rule intersections of integer supporting halfspaces.
All verification checks run in exact arbitrary-precision integer/rational arithmetic
without assert statements, remaining fully active under `python3 -I -O run.py`.
"""
from fractions import Fraction as Q
import json
import itertools
import math
import sys
from collections import defaultdict
from fractions import Fraction
from decimal import Decimal
from pathlib import Path


class Reject(ValueError):
    pass


def need(condition, message):
    if not condition:
        raise Reject(message)


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def det(a,b,c):
    return dot(a,cross(b,c))


def prim(a):
    g = math.gcd(*a)
    return tuple(k//g for k in a) if g > 1 else tuple(a)


def vertex(x,y,z,w):
    need(w != 0, 'vertex at infinity')
    if w < 0:
        x,y,z,w=-x,-y,-z,-w
    return prim((x,y,z,w))


def hom(a):
    d=math.lcm(*(v.denominator for v in a))
    return vertex(*(v.numerator*(d//v.denominator) for v in a),d)


def disp(a,b):
    """A positive scalar multiple of point b minus point a."""
    return (b[0]*a[3]-a[0]*b[3], b[1]*a[3]-a[1]*b[3], b[2]*a[3]-a[2]*b[3])


def normal(a,b,c):
    n=cross(disp(a,b),disp(a,c))
    return prim((n[0]*a[3],n[1]*a[3],n[2]*a[3],dot(n,a)))


def side(p,a):
    return dot(p,a)-p[3]*a[3]


def tetra_center(vertices):
    a=vertices[0]
    b=next((v for v in vertices if v!=a),None)
    need(b is not None,'one point only')
    ab=disp(a,b)
    c=next((v for v in vertices if any(cross(ab,disp(a,v)))),None)
    need(c is not None,'collinear input')
    plane=normal(a,b,c)
    d=next((v for v in vertices if side(plane,v)),None)
    need(d is not None,'coplanar input')
    return hom([sum(Fraction(v[i],v[3]) for v in (a,b,c,d))/4 for i in range(3)])


def prepare(vertices,faces,planes,all_supports=False):
    """Verify a spherical, outward radial mesh with strictly convex folds."""
    need(len(vertices)>=4 and len(set(vertices))==len(vertices),'duplicate or insufficient vertices')
    # For H polytopes with positive offsets the origin may be used as the
    # radial projection centre: a one-cover test below certifies it is inside.
    origin=(0,0,0,1) if planes is not None and all(p[3]>0 for p in planes) else tetra_center(vertices)
    normals=[]
    edges={}
    for idx,poly in enumerate(faces):
        need(len(poly)>=3 and len(set(poly))==len(poly) and all(type(i) is int and 0<=i<len(vertices) for i in poly),'invalid polygon indices')
        a,b,c=(vertices[i] for i in poly[:3])
        p=planes[idx] if planes is not None else normal(a,b,c)
        need(any(p[:3]) and side(p,origin)!=0,'degenerate facet')
        if side(p,origin)>0:
            need(planes is None,'halfspace does not contain radial centre')
            p=tuple(-x for x in p)
        n=p[:3]
        if dot(n,cross(disp(a,b),disp(a,c)))<0: poly.reverse()
        xy=[vertices[i] for i in poly]
        need(all(side(p,v)==0 for v in xy),'non-planar polygon')
        for t,(i,j) in enumerate(zip(poly,poly[1:]+poly[:1])):
            a=vertices[i];b=vertices[j]
            inward=cross(n,disp(a,b))
            # All non-edge vertices strictly on inner side. This certifies
            # the polygon is simple and strictly convex, including its order.
            need(all(dot(inward,disp(a,v))>0 for u,v in enumerate(xy) if u!=t and u!=(t+1)%len(xy)), 'nonconvex, collinear or self-intersecting facet')
            key=(i,j) if i<j else (j,i)
            edges.setdefault(key,[]).append((idx,i,j,poly[(t+2)%len(poly)]))
        normals.append(p)
    need(len(vertices)-len(edges)+len(faces)==2,'Euler hull identity')
    adj=[[] for _ in vertices]; face_adj=[[] for _ in faces]
    for (i,j),inc in edges.items():
        need(len(inc)==2,'unpaired edge')
        (f,a,b,c),(g,d,e,h)=inc
        need(f!=g and a==e and b==d,'edge winding mismatch')
        need(side(normals[f],vertices[h])<0 and side(normals[g],vertices[c])<0,'flat or concave fold')
        face_adj[f].append(g);face_adj[g].append(f)
        adj[i].append(j);adj[j].append(i)
    need(all(len(ns)>=3 for ns in adj),'isolated or non-extreme vertex')
    reached={0};queue=[0]
    while queue:
        for nxt in face_adj[queue.pop()]:
            if nxt not in reached: reached.add(nxt);queue.append(nxt)
    need(len(reached)==len(faces),'disconnected mesh')
    # Link of each vertex must be a cycle, ruling out pinched vertices.
    # For H input every derived vertex is simple; the local cycles are
    # automatic when the three polygon corners and the three edges coincide.
    links=[{} for _ in vertices]
    for poly in faces:
        for t,i in enumerate(poly):
            prev,nxt=poly[t-1],poly[(t+1)%len(poly)]
            need(prev not in links[i],'vertex link repeated')
            links[i][prev]=nxt
    for i,ns in enumerate(adj):
        nxt=links[i]; first=ns[0];cur=first;visited=0
        while True:
            need(cur in nxt,'vertex link dangling')
            cur=nxt[cur];visited+=1
            if cur==first: break
            need(visited<len(ns),'vertex link not a cycle')
        need(visited==len(ns) and len(nxt)==len(ns),'pinched vertex link')
    del links
    # An oriented radial face contributes one if a positive ray through
    # the ray centre hits its relative interior. Degrees cannot change
    # across a shared side, because the two oriented edge arcs cancel.
    # If a ray hits a boundary edge we choose a different exact direction.
    radial=[disp(origin,v) for v in vertices]
    for k in range(1,70):
        ray=(104729*k+17, 1299709*k*k+37, 15485863*k*k*k+199)
        hits=0;ambiguous=False
        for poly in faces:
            on_edge=False;inside=True
            for i,j in zip(poly,poly[1:]+poly[:1]):
                val=det(radial[i],radial[j],ray)
                if val<0: inside=False; break
                if val==0: on_edge=True
            if inside:
                if on_edge: ambiguous=True;break
                hits+=1
        if not ambiguous: break
    else: raise Reject('failed to select a generic test ray')
    need(hits==1,'radial cover degree differs from one')
    if all_supports:
        for poly,p in zip(faces,normals):
            allowed=set(poly)
            need(all(side(p,v)<0 for i,v in enumerate(vertices) if i not in allowed),'failed exhaustive hull support')
    return normals,edges,adj


def fraction_string(value):
    # Decimal(int) is exact and permits printing trusted computed bignums
    # past Python 3.11's limit on conversions from arbitrary input strings.
    a=format(Decimal(value.numerator),'f')
    return a if value.denominator==1 else a+'/'+format(Decimal(value.denominator),'f')


def centroid(vertices,faces,mode,bits):
    """Accumulate tetrahedral volume and first moment with exact arithmetic."""
    same=len({v[3] for v in vertices})==1
    exact=mode=='exact' or (mode=='auto' and (same or len(vertices)<350))
    scaled=1<<bits
    total=0;mom=[0,0,0];slop=[0,0,0,0]
    for poly in faces:
        a=vertices[poly[0]]
        for j in range(1,len(poly)-1):
            b,c=vertices[poly[j]],vertices[poly[j+1]]
            den=a[3]*b[3]*c[3];numer=det(a,b,c)
            if same and exact:
                total+=numer
                for i in range(3): mom[i]+=numer*(a[i]+b[i]+c[i])
            else:
                if exact: total+=Fraction(numer,den)
                else:
                    q,r=divmod(numer*scaled,den);total+=q;slop[3]+=(r!=0)
                for i in range(3):
                    mnum=numer*(a[i]*b[3]*c[3]+b[i]*a[3]*c[3]+c[i]*a[3]*b[3])
                    mden=den*den
                    if exact: mom[i]+=Fraction(mnum,mden)
                    else:
                        q,r=divmod(mnum*scaled,mden);mom[i]+=q;slop[i]+=(r!=0)
    need(total>0,'volume non-positive or unresolved')
    if exact:
        den=vertices[0][3] if same else 1
        axis=[Fraction(x,4*total*den) for x in mom]
        return hom(axis),(0,0,0),{'type':'exact','coordinates':[fraction_string(x) for x in axis], 'volume':fraction_string(Fraction(total,6*den**3))}
    vlow,vhi=total,total+slop[3]
    lo=[];hi=[]
    for i,x in enumerate(mom):
        ends=[Fraction(m,4*v) for m in (x,x+slop[i]) for v in (vlow,vhi)]
        low=min(ends)*scaled;high=max(ends)*scaled
        lo.append(math.floor(low));hi.append(math.ceil(high))
    # Use an integer midpoint and a rectangular interval in the same scale.
    mid=[(x+y)//2 for x,y in zip(lo,hi)]
    err=tuple(max(m-x,y-m) for x,y,m in zip(lo,hi,mid))
    return (*mid,scaled),err,{'type':'certified_interval','denominator':str(scaled),'lower':[str(x) for x in lo],'upper':[str(x) for x in hi],'volume_interval':[str(Fraction(v,6*scaled)) for v in (vlow,vhi)]}


def verify(vertices,faces,planes=None,centroid_mode='auto',bits=224,all_supports=False):
    planes,edges,adj=prepare(vertices,faces,planes,all_supports)
    c,err,info=centroid(vertices,faces,centroid_mode,bits)
    cg=c[:3];dc=c[3]
    bounded=any(err)
    def sign(coef,off):
        val=dot(coef,cg)+off*dc
        tol=sum(abs(x)*y for x,y in zip(coef,err)) if bounded else 0
        if val>tol:return 1
        if val<-tol:return -1
        if tol==0:return 0
        raise Reject('sign unresolved at centroid precision; increase --bits')

    stable=[];unstable=[];saddles=[]
    def point_minus(a,direction):
        # dot(G-a, direction), up to positive denominator Wa.
        return sign(tuple(x*a[3] for x in direction),-dot(direction,a))

    for f,(p,poly) in enumerate(zip(planes,faces)):
        need(sign(tuple(-x for x in p[:3]),p[3])>0,'centroid outside body')
        tests=[]
        for i,j in zip(poly,poly[1:]+poly[:1]):
            a,b=vertices[i],vertices[j]
            tests.append(point_minus(a,cross(p[:3],disp(a,b))))
        if min(tests)>=0:
            need(min(tests)>0,'degenerate projected face boundary')
            stable.append(f)
    for i,ns in enumerate(adj):
        v=vertices[i]
        tests=[point_minus(v,disp(v,vertices[j])) for j in ns]
        if min(tests)>=0:
            need(min(tests)>0,'degenerate vertex normal-cone boundary')
            unstable.append(i)
    for (i,j),inc in edges.items():
        a,b=vertices[i],vertices[j]
        direction=disp(a,b)
        t0=point_minus(a,direction);t1=point_minus(b,direction)
        need(t0!=0 and t1!=0,'degenerate edge line-foot at endpoint')
        if t0<0 or t1>0: continue
        p,q=[planes[t[0]] for t in inc]
        np2=dot(p,p);nq2=dot(q,q);mix=dot(p,q)
        ca=tuple(mix*q[k]-nq2*p[k] for k in range(3))
        cb=tuple(mix*p[k]-np2*q[k] for k in range(3))
        l1=sign(ca,nq2*p[3]-mix*q[3]);l2=sign(cb,np2*q[3]-mix*p[3])
        if min(l1,l2)>=0:
            need(min(l1,l2)>0,'edge projection on normal-cone boundary')
            saddles.append([i,j])
    S,H,U=len(stable),len(saddles),len(unstable)
    need(S-H+U==2,'Poincare-Hopf identity failed')
    return {'status':'verified','vertices':len(vertices),'edges':len(edges),'faces':len(faces),'stable':S,'saddles':H,'unstable':U,'stable_faces':stable,'unstable_vertices':unstable,'saddle_edges':saddles,'centroid':info,'mono_monostatic':(S,H,U)==(1,0,1)}



def primitive(a,b):
    d=math.gcd(*a,b)
    return tuple(x//d for x in a),b//d

def plane_through(p,v):
    return primitive(tuple(x*v[3] for x in p),-dot(p,v))

def feature_cells(vertices,faces):
    planes,edges,adj=prepare(vertices,faces,None)
    cells=[]
    for i,(p,cycle) in enumerate(zip(planes,faces)):
        cs=[plane_through(cross(p[:3],disp(vertices[j],vertices[k])),vertices[j])
            for j,k in zip(cycle,cycle[1:]+cycle[:1])]
        cells.append(('face',i,cs))
    for i,ns in enumerate(adj):
        cs=[plane_through(disp(vertices[i],vertices[j]),vertices[i]) for j in ns]
        cells.append(('vertex',i,cs))
    endpoints=[]
    for i,j in edges:
        direction=disp(vertices[i],vertices[j])
        endpoints.extend([(i,j,end,plane_through(direction,vertices[end])) for end in (i,j)])
    return cells,endpoints

def square(direction,denominator):
    return dot(direction,direction),denominator*denominator

def lt(a,b):
    return a[0]*b[1]<b[0]*a[1]

def projection(active):
    # r=sum lambda_i a_i. The active equations require Gram * lambda=-slack.
    normals=[a for a,e in active]
    h=[-e for a,e in active]
    g=[[dot(a,b) for b in normals] for a in normals]
    def determinant(m):
        return m[0][0] if len(m)==1 else m[0][0]*m[1][1]-m[0][1]*m[1][0] if len(m)==2 else det(*m)
    den=determinant(g)
    if den<=0:return None
    mul=[determinant([row[:j]+[h[i]]+row[j+1:] for i,row in enumerate(g)]) for j in range(len(h))]
    if min(mul)<0:return None
    return tuple(sum(x*a[k] for x,a in zip(mul,normals)) for k in range(3)),den

def measure(vertices,faces):
    cells,endpoints=feature_cells(vertices,faces)
    # The midpoint of a tight directed enclosure keeps intermediate integers small.
    # Distance to the same closed set changes by at most the centre displacement.
    # The recorded bounds below are rounded outward after this transfer.
    c,err,_=centroid(vertices,faces,'interval',224)
    center=c[:3]; scale=c[3]
    eps=Q(sum(err),scale)
    data=[(kind,idx,[(a,dot(a,center)+b*scale) for a,b in eq]) for kind,idx,eq in cells]
    best=None
    def consider(kind,idx,num,den,prior,active):
        nonlocal best
        norm=square(num,den)
        if best is None or lt(norm,best['sq']):
            best=dict(sq=norm,kind=kind,id=idx,delta=(num,den),previous=prior,active=active)
    # For a point inside a cell, the distance to the complement is the
    # minimum of the individual supporting-plane distances. Minimizing over all
    # the planes already accounts for boundaries where multiple inequalities meet.
    for kind,idx,cs in data:
        if min(e for a,e in cs)>0:
            for j,(a,e) in enumerate(cs):
                consider(kind,idx,tuple(-e*x for x in a),dot(a,a),True,[j])
    need(best is not None,'no resting features')
    # If a single violated inequality is farther than the current candidate,
    # the entire intersection is farther. For surviving cells enumerate KKT
    # active sets up to ambient dimension 3. A feasible projection with
    # nonnegative multipliers proves optimality by the projection theorem.
    for kind,idx,cs in data:
        viol=[(a,e) for a,e in cs if e<0]
        if not viol:continue
        if any(lt(best['sq'],(e*e,dot(a,a))) for a,e in viol):continue
        certified=False
        for k in range(1,min(3,len(cs))+1):
            for ids in itertools.combinations(range(len(cs)),k):
                p=projection([cs[j] for j in ids])
                if p is None:continue
                u,d=p
                if not all(dot(a,u)+d*e>=0 for a,e in cs):continue
                consider(kind,idx,u,d,False,list(ids));certified=True;break
            if certified:break
        need(certified,'unresolved projection of '+str((kind,idx)))
    # Projection of the centre onto an infinite edge line hits its segment's
    # relative boundary precisely on one of these endpoint hyperplanes.
    edge=None
    for i,j,end,(a,b) in endpoints:
        e=dot(a,center)+b*scale
        need(e!=0,'degenerate endpoint')
        frac=(e*e,dot(a,a))
        if edge is None or lt(frac,edge[0]):edge=(frac,(i,j,end))
    def interval(sq):
        # sqrt(sq)/scale, enclosed rigorously on a fixed decimal grid.
        places=39; unit=10**places
        lowint=math.isqrt((sq[0]*unit**2)//(sq[1]*scale**2))
        l=Q(lowint,unit)-eps;h=Q(lowint+1,unit)+eps
        lo=(l*unit).__floor__(); hi=(h*unit).__ceil__()
        return {'lo':str(Q(lo,unit)),'hi':str(Q(hi,unit)),'approx':float((l+h)/2)}
    n,d=best['delta'];d*=scale
    # A rational point a little beyond the boundary gives an explicit
    # counterexample, confirmed throughout the true centroid enclosure.
    out=None
    def signed_count(delta):
        found=[]
        for kind,idx,cs in data:
            signs=[]
            for a,e in cs:
                mid=Q(e,scale)+sum(x*t for x,t in zip(a,delta))
                tol=Q(sum(abs(x)*y for x,y in zip(a,err)),scale)
                signs.append(1 if mid>tol else -1 if mid < -tol else 0)
            if min(signs)==0:raise ValueError('possible boundary at sampled displacement')
            if min(signs)>0:found.append((kind,idx))
        return found
    before=signed_count([0,0,0])
    for factor in [Q(1000001,1000000),Q(10001,10000),Q(101,100),Q(11,10)]:
        delta=[Q(x,d)*factor for x in n]
        try:after=signed_count(delta)
        except ValueError:continue
        if before!=after:
            quant=10**24
            delta=[Q(round(x*quant),quant) for x in delta]
            after=signed_count(delta)
            if before!=after:
                out={'dv':[str(x) for x in delta],'stable':[i for k,i in after if k=='face'],'unstable':[i for k,i in after if k=='vertex']}
                break
    regime=interval(best['sq']); strict=interval(edge[0] if lt(edge[0],best['sq']) else best['sq'])
    return {'units':'original input coordinates, Euclidean norm, fixed geometric exterior','first_feature_cell_boundary':regime,'first_contract_degeneracy':strict,'nearest_edge_endpoint_plane':interval(edge[0]),'endpoint_edge_and_vertex':edge[1],'feature_kind':best['kind'],'feature_id':best['id'],'originally_active':best['previous'],'before':before,'verified_example_beyond_first_boundary':out}


import base64, lzma
SUBMITTED_VERTICES, SUBMITTED_FACES = json.loads(lzma.decompress(base64.b85decode(
    b'{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;BOl#pIrbg=m$olk+R2EgY$PMn_eb)gP%a{7aGW(zK{o;p`Wc>8BOj*HF7bM4*K&RbtL'
    b'zohRBA{ZbK`0#XZZ$UMEywU_gL6dWqs6N{yp}P}#1qdUp92pJ}ZBHHv*s={yTi3u9}*8p}|8u}=L6c_8)xsQdSE%qoX@C)exrk'
    b'GYD_s$GPcWDB}0WP{p(g*pEBHc~pZ6lL#RXBR%p^qRXHX~s?Y+Q<@`Y|q3oW8AoAd10w4D>XD48f@kl7V^e--)8#pvB9Ra>jle'
    b'un%+JD83JaI2d&&%ZYzBhcjfrOh-6jqou>glM8Oo{sUR***{l<6$=S7~K%|ihHj6O)p~GEsc25#wlMQ=!Z>?n|#pK&nvIDWYgu'
    b'&Rumc_dwd^BOWcc$kffh)^f{$pH36ylllgvY5RBu=dMeQ<_eaR|S+ITZjJkY9Edv<D}OaGwf-z&pDtzd6rj-GNld)4+$TpP5tZ'
    b'CJToSyYk8Cd<@M{b0_TvrM@|rtPNwyPAi4pN9WYv=O!I>W*mJ?|4CJ6SPvXUgCQca%Bc)KnZPk=KG5KP@JJlGX~%}y@<zB4VMi'
    b'ksZ$$E(;G-^K53-DiHh8a_Y(+)yEyb5meZ@@qaY#J3IelcM;ab@sk7c!$W06dFuX*utA=#x)CI2V^Jb81weILTLLk8f006JGt)'
    b'U}m73AtaXFn&0s^0<=6w=s3?*|{}`hGku9AALp)KEr*8c(INpZE~$!+fXuXsk&Nlbtsc#O-Kkb6__0A_phDGx~4Eu{IZJ;8+<A'
    b'4i-q-)gUh^$6OFe3isffHWJgfjZjPIz7t2&iZ2Pu@@W!B^70=g^v@m8|rD7>Ea-22vo(%N5E9CA1JUKi2f@YKVzaxZ;A?wQnIO'
    b'h#aj6XSNKdNLNpap1wwa8;v4pbDSNPo(@rnpQwD^emp20P=&qO$uEWJ*slRNZ--6#7Z;RysV$BB_&B&~_7W^`z-T9G|JMaw%gf'
    b'EA=&l5;-#XWXtpAla<hU+)g-YL(~)Q#M-N)*|8#}Ay`g}@>8}`Ec!$YSsYTk^^wdOvU!zvMc1hD)4!;F7H34LvL10Nt8Z|R^jX'
    b'|AFHb(INR|EC!{n&NCDWyepS1MknR+hxbgn;N3D9=>G4Q3h%jv=eqS7|Ad`}ovCM(k|BHs7Nx-y<NG%n3+7`;N{uwwB}syDm`8'
    b'uETh4CH;o_%|&l5#Znh%B;ya7ap1%8Y1mJlh)*V0+nGMCKf8X8EINIhU~BOIur7D{vdkL`JHV+(V&>|RVB{1E&vtse#rmU#xSp'
    b'R{BrQOv$`rCLnSMAP~iW%p^tCjC90L5-k84>TOvEb^R>4&K8&`IJEE4JF<ru8g%sI?bjVeR01CCUgO?5c!M`_8?chyI>QtMzb<'
    b'6}$?hy&bS3H1i?(sA4ss7MUw83x2&P0yREw=w%);9iYdG87PEQ8sKcrg1alk5Z8N_NrQ1q*LU1@0hR#KV*~J-DiKoomgpwQK>_'
    b'h5oD54VTMu7KEh*D(x0q@KLQ-)<Ib8I-IJc^Sus_d5PjGYdObkB|t~k$b3%_|9t;6%9vP4(a9PqQ^>n^9aHj)X<?3rv&woo$sq'
    b'2$&9gZZ{Ak1;kNA?L@wxSRpC#m}d@!-T<B<l5u@-WK@h3pPNuq8V5H^B{F>9%lqqiynsKjMpcCPajI$1*l_LzzG2(G8NXPawN&'
    b'bCt@r_Cgg`Za?<(~t;SUB%eV8fE>%QUB&jdXdFWrKXrym2%cwTyQaX85Cb^hsRpZLUH~lU8z$J{oL+^e19pBFkI=>Y(`^$<Dy!'
    b'iscUriW;tOje7x{#<N3Bw(Xd;j9B4IKPb1o(D8mjqrASXMP!yp=g#VxxY+kzRbC&gbIWKS?%jz^sZFdPre4sa3Zy)o<==3kgGp'
    b'5)g>jLEw%5^=9>yHVsW{G?<-{{#cTfY;LYvAK(7*_)GPhbF6z8tR!$ZE+S<Y(7Q3F-tp%Zil1<Gwo=#_Pv`y(wT;2h`4vNi-@5'
    b'xKSrhNQfQZzOAJLF#?HNu~nhakPbpr?m*+%{{7y04PLpWb2h>SO2A_2UEc@;WvA|}6AxrOjUS&XpA#&xxb8hXN4x&^x4ckQn`q'
    b'maFo=K5%&;R|_BmlVRQDwQodrs-c_C}L#RxtpQ;rnCj%e+Z{6jhm$qzwSSeGTp@JfHwtbwT_x{v}^#UCbV^r%x|^Fi7KCBdFYE'
    b'SGHWilnZ8kRNxTmRBn?Pf4FPCs5$HpWM0<#dwHf;jQ17_h*aHxqbby8giql_{baEgo<mCLg6+P=Dha37}Ad4>aYP1XZm~RQys?'
    b'I9Gy4e)J5DS;Cl_LwNJ7#U!31f;dj5Eg%)lP(=P)Im9q^WnjG0t&pas{A4ezz@9Bevd3L18HPBiMj0X2VvU<uGQbV=_MK=1(zL'
    b'rR$I%x*bquE-KwUfdg#GMf$Q;Gh8T5i>#RLDJM<|z#ido|Z{l|zrUIXo#&NXho0%mmX|jPZ^<h~-MHvPUA@u6d$TJO6$;P4)7x'
    b'4U1IqNN?{PJ&tz!H5vr)4qRx+Mwx-L%^+|gq|J8^CYmt{vbW^$9nfLxipH6P8Q>v8G)UcWlYgO1_nrn<a@L#A4dosuJ~j(-VA|'
    b'`wu~P-<!^O#@;tKI31AR+kF>L%V^diu+rRui6wMBSvg#N4}=SVG4$Txx*CwCA25{d0STQtq;WuYfVHQ%GpD_BG>rPN_TNA^x4@'
    b'*lj+36W<Z*?rP_^Cn%Va?+?USyQb!L|Xe5wfiOj{U=_}Ex3Bbo$!n5!VE|nFhC3Y>t+pk2HD4P>i!N^MIVo=!4#+Veus)%$1*W'
    b'KOP`R!1r7=f7&uJ4Qy56n5G%7S>Mp#vNJ1KQ%udABVJR4H6`~7yko&Nlb<<Qc=6xmJIiLm*3j~`67=S9&hc0?ZFy@vsNl8^j<B'
    b'gXJH5)dLnbRyQ{FZ9|?-jG%0FCn~8Y2~XpRl$?#>cZWZW_)q)hm8+nyP{YHsas6bPU|%=2wA&0>`WOdvw#34=`Nz5us7A`3$_9'
    b'0kfT~Kg1k-qia?AMMr44pY&`Iom^sX!+)l_Pz@nV#I{#dbLHk$7(~?7kMn!KK^OVXJ$^O_qR}h2AVi>ZO`|mCERsHCEmLH=u1N'
    b'|SxW)u;&;fGEeGz~Irwt$}`dtdExH$<g>y@~NAv@Gv70ifKGiqLV#Vv%=(l-L(Jqrd&v)-Rm5XmE}7qM<%b9~fy4KKXyC7z?-T'
    b'AFp$JpYA^pH>K<!yA>?{RFmaG{F&>*SY@S54azi@y8gqhr2vkf3AfWcS@trsQ*Z8W&=IRq8cGYE659thW(vDWA#Y8?5vNCI|u>'
    b'UHm`%g4;n|Tulf;S!z0z^q+jRs2g`B4f&0B5(7b~e8*J?`9Z@dQmGDZ?|8ELE%BYH7M^pUenplmfOzNKce5wnsvk_fp%>MwAOL'
    b'FAh%U+~|6+88Pg@zCN0ss&4`H4>(9c#ML`CfF2MECCc;?2a~2@m)htYc6-!u|q1vFuA1<0+;p!Z923!UCD)FKftO^VUUd`Nb9G'
    b'KPw&YXH`0Kx2*-g=~-u7w1SttCSdK~_@0-Tpx$g(<jOLmmaZImq#v?VYt|iKMF-il?mYlbfv}1HA=j6Sq({&uQyb6iKBcl&EXQ'
    b'~b8Z7D{&UOUIVh*{RN$_z;9$~uj%@M*2BM-QpE#wN)5>LFWogn5GAC{d|O@4u&v#yxEdWq$8JpX80{zVj2bBhVqVgc&H77Ne%('
    b'I(1e*}Y%RmlEd?R;1Y;a#@yVdgOQBDH(V0GYoC=4MHPiElSK-WBv`OI_p*QY8)e4wmF8qCv@2;#QF_-tcqvs|FF2T?s9qlTBs6'
    b'wuUSAm`b&DC<f>wq5d3FdJ<@(vygzZ~10O|a`0J$fSl*1+%j03i#-i-%t!336gMAPfaZW%-vr0@ScGC)%Lt-@)z8-lRBnZ9n(!'
    b'Db4%FOzPk52NdDj~xCl>9isY@&H<j@6tl3MM#qQNc7l(S$%i_>`G|`!K`qjZdt0I&-r-ocAs_8suMca#9()VS}UlViLV>!C3O~'
    b'4r7<&)b2W+?Jzm;#jur*++GMwVy}nSncPB3tnwM~jP1?A^NomSE2ThYmr{2Tm&Dt?6IV-hE6hzl@0vzAVZD>Nx5f?!?j|S$7M%'
    b'{ukBBD21Fg8M2motncFu%RPu#140csTahJfHXX6g7+hbZm}FFxBY;SDtwPDO{}6l!8<9W!w$irA6{SbbCMXtm_$0_x)(pe43{3'
    b'ho$_6XH@BF=Cn^T?=qe7ss@mS=SJ?Hs@`z|KHfQzqymfpKLJsL2d!|&3zd--hq!Mko9~nqMOtZb3R%u>Aw6Q6!u4xC<F*g3QP{'
    b'XSTI_~3E#_>66sT`wR6OhFd@p>(`mY{`-O&`J%%J2t~c9%ZeXFQeha|uOPw!7S2o5~8)YbW%2Ti}6~yF4Hf#n^s4VHMB2Xm(V+'
    b'Dm=l4>`FGqY1k+Y$%%t$gKgNU~`^8`p10bYln4L%M=tIo!x<zD=Ko?e1Y~<Y+Ye>StbQU1CsKmM`0pd@Zp4yr1=0mF^_TSD5C5'
    b'lV2%x&k~&R;w{<8@%NM-?Nggv&MbwyyZagMdo7Ksj%^nH3)+YICF6qsbl~%<g+WHWgtKu7rShrh!=SIG*}Tu85$r)V#^c^L{%+'
    b'5RpDEn9^b=qW<UCbYyGyPk^qc+iJU`*G2WxrUU+q$!Z!qK!pO9FR5tla{GZaFKgLYWUWAx|F9Fmj&_}O@i8idAkvx&_-X~p|E$'
    b'@P4RSfu;FNv^ZyX7gv%$5d#TgYNhU0jgJ{1Pl%~kA><F0WPk08Z;s#*S)+I%N-mrsTiqJ%^Q)4RTb1`M{~V+?V_8XWe8J={Ep9'
    b'y1u_0H3hXP3CAi8)+%}dLwc8?E4De)L#a^3Mii)3Gx(y3}(KehENPY>Ty56%qoigZJ;5J|!>@#TDXAPn0>k$voCI{!;bi$B;+v'
    b'<(6XzUu}J78M&{A9Fdf3{Y2GkZhRttDv7k#cv5iab3c5qg8a(y0i{2|0F_FFRJ30jVy~A2Uh0+QgSD6U0PQVh_af@vAzX%m90i'
    b'`5s9z%GljM1eH1pg<lR~yu0pT%ZrzabO92e$09fKZBg|4F8$86mT5k)1TA+=?WGpY3`-GpdMiiMqZ)}IZ#Uf!E<>xWN16YA=+Q'
    b'DUCwz)3d>y)n?z9#pfdn;)><i+}KJAf_6~!g7*cZ+=V#_gdBu+vAc=(Jf!hLbW+X^*D4gcMaRWow&n*R=JM#Vr_Al`p?n&)bRA'
    b'=M~eoY2U72dwTnle_1;m!NTv;Fg;3!Ow+B0X}uth>TWASfa*TdRo*{2Czzl<7MQ0;s+vc39X!A$ZvamJoFG*rd*vQE%1GZmB%Y'
    b'ME{a`rtDH>%-B72X5p=&!NcxxrKp!7w|E9zbMzd^V_QDaCC5V41Yj_f{z`qH+w|>JjEmY^G37nO!hy*eNwQX+CLu%mBUvH<>7='
    b'P>+WJb6C40`^v!&X_0%O1RhqiC>(^Krc8>vL*MvPzXtDZ7!Q#b?o{ufe14;rc;2e<^Ep+CHDew32WhfQn~A-4@$;3Q_5%eC;{Y'
    b'ePI~$bUuMU1YF#5yrt~mD@GphS)pizEmF47&#>2?TBmm0#7>J@PR`@vcV~qw$>QWmi>-FQQob{-gY%_uYtlAt@t@1pZ&-vgL3p'
    b'uU=;_WZX&}+0*4sr=b)2l&91KpSXQ*$d5XNuuLa)i=!}00Tvn6JuMTDpcP;TkiCEx1tMc-H`5i4Pf779%BDGhr+YSY#zzvVX_Y'
    b'aMQ*at>j$)y`lmip3=Lvt~6SlCM#GS;0A&&z%^}%ii0$Rpu0<Q^4j*GH6HQrDw(>nJmT<KbozAx|`L9UZE8V6;|#CN`u5Q!)iT'
    b'-;kE%LUS|C-z0gDcy0I%kND5pH$;u=0j#P0!3=yZZ3#DdOQHWs-Ixal*QV5W^01^#5j6%P&db-W`Qx2kQ)fe-2*4@2bVO;#-`&'
    b'n_IhNuY$`pmuQPrWL&!wvH%sF`45EI54rz6SNiJ<4nssxnmQErkLaRINXoj%~Rrw0GqleDBLz9QS(w{QG@oEZfu2_JQU+VifrP'
    b'EU<=X8bKo)=OGq(PD7;JCO_UXCefif@Js|`H~9ulMP~PL(@erRA$;UXx#03WtN`d?dG*AInH%PS%vuE942Tqo6AnEa2ZN44*n9'
    b'^AS$GX91M!uPkg*@qvRUPhM3@tv9r4qaZ#BRY;wVUZi%%w!cP3?Q#;c11{b!h+&e3CZ_`lbQ6Ng3pa~i@9pXEH-(QF}jsuDtci'
    b'K)&~TAuvo?|2m%B-f7HOL9naB<K}GKoyTPmRfv)iZP1>a?4>?dpK)zvD7F~U>t7R1g7s;C-t(!(!XCW27f>Cu)Z4sEx-m2LG7h'
    b'xnCJjvm^8p2`XlO`4VH^swOUS`{~kko1$llNI?z`RtNq|Wj&KQT!AJ(I&snMxVTbU1KTbL1T4TQ<884NE5wjWdRrkn$37+TgH%'
    b'yaXiM@qeccQGhSo{_wg@@(SqMgo+g4@3Ph5a75fUPMwoYq9cydVTT&bt|%cT)8IRIlquhJx`6U(bQrdYhcxQn@L4MrurMof;QL'
    b'6-f|8bX6K4#ZM5axWq)gty8*VS_QLmfXvM7V8ghIDT`=)8zb+6Qi8n1X<!k2{jLL94?pn8(ReWnU;;u~Oy2xgI#G#w<IQ`nO!c'
    b'HgRg+PTCHJTe@s$8J;ju7ysGx4ZPle{cg_Fg*hPrd;hIeoaB}`Sky(s`6X2@Hl(Zt4C<h4`c`}^*xnvefci7*QFW`v6vCiU$+7'
    b'~FEh3Hb^-7~HeORdHtZDqRopW`v##{rL89;g;$c#QIkMaC~dDcf2f2qegPg_Tc;(2hyMiIS6DUe5yz(uItVhe<oYonia&I?5F)'
    b'Vl@K&hJ~a!tz>hUB!4u2jX**%Tw5#HQam^4wNl{Kony58#^tD=^{2HFUa)tsV*Su-+#71noI4l2<d&2f}S}967vP=~G!OA3|SS'
    b'JW!VW6#`=me@1`5aBUmh*<%N#bH=oDo4aJ>UtTEk@Mydj;5Y%gqr^&_2(4pqHQO2?j&{TBkE!!+zl5xr7t}zN8oWlw<KF)m>FV'
    b'ZipX?6WSld$e700H*h+B4fRnfL8-EQlZi{*2BPmdr0e2-E+46ujuJ?jH{9q)gv><QPoZlX+Wq-IW=K1cht3bDN$od7Pdye_l=P'
    b'$+<M(9DN{zlRUc_eyNbr**SGzer#!YD{Vw&qowbVHO#?_(s4ow=dIH`%mVc(QM7~MTqdNYtu#<rR-upf1@%=m%5F~N;7+VDcKa'
    b'hyQUpklNGLP5r55y|ya3AFQxjMe5yLbJ7(30B&AgcS;e(c9D&z?vyHJ3WOrI|_`?5^h9nW_@dE#mIS4nE|FYHc#Cd;7xr4p&q!'
    b'-qV^|1hhvdw_!u>%q(E6uw#FZ>RZpqK(34FEfci%UpVyaL@arM>qCnf4UgZl$T|idEH?pF?M6KAZEIFZCPoRrmZ96mR)_kaAYx'
    b'NEf`h4thl;_Qa-!3Cksiq}*l?AL0&>QqF6>yhbKuyK8Kk0mO&0{2!Vc}8gkof5GGuWq{4NOp$)D(!@CNF0v?=d|IDNQ&N(M^4B'
    b'R`GJgr4>(&!S%~@saN&Sz__G_bgE{EuS+1)w17s(7Ri8v1~0}zXlAcbMY$YM49Ly{IC6v-iX+^Nk%HSZkQ_jJCmCAIIbT?s6rN'
    b'xRj`plzX50wZc}vHJkw9mmpDi}{y((bL{U20XkzR-^w!ctX0=~ex;fECOhn1^_`<eU51$dfB>6=Wm8=sD|qmf^Rqc6xV6XgbW&'
    b'5IrNyMpOERUON}=VdXkIpL8C@OW=OV&i+MrYnMA*+6dUN2{o8H9x?|Ka6|lQ5mvgv?6OML|`H@)*}gOgVy{4P$C=L4p&En>#P+'
    b'<^r<f<_H8b^+ForXOze+veMt^Igm|er(~Up*YSB^NqNRSE$1Gjxuxiu?e;>fCY$22x?Q)M>I~<OVI2vcrC>f}odmz-jz!JdgsR'
    b'BOor+|#5`Kl0~Be$Vl=0%YKgQ&WWo;cv!F76F2&V-pmY2FTPL289#j&8P^^eJ?3OiIWF^3sDn8@$HkUE<flgP^*`oSsotw6J>h'
    b'@&;+EqW=+|POavb@SO?)ESDx8&#C1&Qy}u$Ladw}n2#RV#sOoZyE{EpWdKSSzAg+zlTQ29270q^Qkg#i-89sR>igeI-~p183%D'
    b'xz=y2i~o>1f&lUkbRr1V|lTA^(OZ|Rv3B3PXKu?3zwsKM|i<7QRfcdM9tKmI(XeiS%<<p+4FF8(2JX2TA^gzN|WD)rO*_;9dE*'
    b'|2G~en}orPgz@8Fl!cY<KviduA`lF1T3_{WfH~D!9ajX>X2c$sc!NrQe2l2zWQ(L<NaPYm%J?$WUSgH)dw{Uy9lD5Bo{c-0SoE'
    b'08%?7E#F*fsZcK(?4{)Rd!U7`{(YT=;+5QJW<^s<TUzxD$z#bmr3;aKW{W_WQ$ZKvpaskNiYAwQJ%J0{|ueLL-b)^=SvFD;w>c'
    b'3(~XqD&Qt`1k4^97vG8bD)p<=zHwSxU+zEt-~Pm~bvRCIbJvk<fK~u^&$=j1;pS)(@%bXh56%wZ&Kp6ytn9B-aqyS1|1N|IZ$)'
    b'NjYY~(q^Fgk4>$IN<Pzh?pM*K*UH<9G7qKPFBVEgHpm$cVhaABT}Aewv@oM0aBQ#~>MtMNrgXP4^MUfEe<_~uHdo7bpv9%D(a|'
    b'qvDvC}*E$I`k9dFjWheZ0Lz|2Fb5n)wN?Rkgt+>i`IR8?`bctd#otPss!teoa}VoDwquCG_CJ!>CZTQGaNE&u*K_*G}}ds0=j;'
    b'n%J~C6ru-cpRHS*}Di}{|Vmn=u*gym5sZGMT8>nI%9kIMIR5n%M9Cm95(+|j#W4Z$$4~(_=hHPcs5LqAyvY`3m5kPXW3V5MRV9'
    b'yY+tXmY>7+GQq-QQl5u(~rmpDnTvIy%{PRAD-GDZE$CvE~JiNN%rq%&#P(L2qfFanDOv=lhZym=PQeRL{u9Y3a?r7wO83MKYuq'
    b'A@W)UbskcAQc&&zkf$b|X4C{CaOm_XEBxCVnT!XIttZ{fDW|ZcJTPq1|p?o*cEz>egZVvU^k$3v}+v!*@YF%m{9Y?_wa^A;M&S'
    b'H+~*)an@(3^Ssk`&dpjzw$5&?tm>ZEf7<vlc|*&|*T_1#llTJ^xEG>pF4@L+AQ_7G4lE~gox+P<0+CzNPstyuXSyp?q;o_6L<F'
    b'NtCKrDiJ5u=f9e(j7JIXQg1X8BhBd;2Q5s}P554n*LG2z=n9(Dum1WNFxp;qp}yE|4~rR~v~`D2X*a-lm-1GTW=QW9;#H=G{By'
    b'qaZg&m3QLW<Er<j6r<Szga&-WRC$1H+`DaEl3^(T9s~qYoLW5d3G~Fe-Q=+2dy|Nc^%FZTC#?b8#I!!8EUAb{2RD8x)ID*RRt7'
    b'=VWelvkfGVnA5ymk_g|%LqpC2ALq~aIVi2k!)DS9BaK!#)&hgBnFfi#7Ou705V!?b2l^j+!@85Vo$?!Mq1KpNyj&GFbWw2wAf^'
    b'mp-nrDVG+Mr7k6)qTJfQG?P^lq&ZwpuR$Oy0f^uVm@wv#p&fyjJM!K4gF2Wd$HEYigo-ZyBWLLOKmPD48n);E(v}SGkpz9S)vq'
    b'OVOCpE2#Oc?Z+}-r#4sjMfHb*)pGZVu_GiIMoPRV$qAmV%6hH@MPLV4X*YHd=4c#9XNiZUg&7*qAxLiv%i;wd<onh3n>IcNw?('
    b'YbB#cRGBf=<LM|JDRqXN?-9%!%b=MYPeNul*C?*h%K{x|}`Ok{Z6e);y5B0TUp7w6-I)96%`JGlZOu<r%x!CekJ@pl_S`o{08B'
    b'ZsvSllH$d-!^7~OtK>qAv*5Q-~DNSGHh>N)^@^o*)4#t+*5ws*K7qFAAqxS6CsMtnM+Z1fNwymPD9mm)ml4pt{K>}00iv3i|^='
    b'KLN{Bmv^n=PsQ-E2YRjx?ie=d6G(BKa0ab8LXlQHHW$~4IufkG#`hQPe8>R~9>}FPrj#)I;voca>(oM_hd}-`yGtJp7vja;YZb'
    b'^+=$At<1Z|3j4VWBAm;9=|FVXEL#hh5u+MI9P`o1%cRQHN&bO1XM5D82qaP#-I{K@mXkZ4ZZfECiy{R>+VzZZt$L1*%iwY30+S'
    b'$FvKjov8d3iX-5t1hxZ$*VNY<fyqtTxaR7->aDfVn}4$q$T!f=c<s{k8sH}v$k(1?+Ts!sPbN>U%Mm)>%uvb#I9@?FBz&dw5OB'
    b';`p%{j@Jh@B+j+$Du8&dXd94TFJa2|$RyZ$3Lw)t_XC$GlF-%rvis6XV+p;ysZaVfKrS!mSS*O4n59p%zLpZ(i6ta}Q$n9ezii'
    b'vMPas>Dt-WaI!SJ|XY0rzKZPIdH=fH#jiwqv}_vfb&(ozlY$1nw_7|smdN&y)SlCfuDD|@vKURkjTxBs#&T`9Q4D#dk8p1BPr7'
    b'h?_&S53rYk|m<lxAcF~f~z3kBX<@!NcP8eYAz9*^(;tTRFpK_18S^h&AH1fq51T8l-;4>O#Ik*##4FDF1`IHun=_rs9bIRt#9q'
    b'r9re5MYiOXvnM1SI}8py)Yil(jB}3Fi!^a-p?NGh|W)nJ!q{)<+cn%hHg7uXJn#pzGq0<S_t(F90Y(Wa0D0s5A=+P0GsFt>d<G'
    b');E$?9jo3u)&@nuNv9345wz+&7o$9*+x2EFgaXro)U}mg4X}j-|0&aH&Y=_J7I~#O4%;r51bWyNPt&5i;6_-R^?-;C6W)J$K4S'
    b'dHdk}0rg4J#DFU(F+@lUrxM!L!G`89G@cd6c8R(2z+KuttOw&oMhg$F-0RlqWSWiUmmAqJe|&G?t-4TxNb;l^WYjwHBRUWK4~*'
    b'r8#$PLvkjXl5Zh?UxuML5K>6H94y`U-BQ7D25-^-M<=O+vB?1<IJ>=F9emZE3*Vp<&Y7ZtCm_V`k2?DH^bVXK8~DU><w;(7G++'
    b'_oK|`Z<k$(`&l!CN*A+s|LD)}L;dZUW5@x~jI=Eg>jb$D`dY0Kx=L;4fK1iL8gco%LiyJ(|pztG-b`ni*5X8!e5rL)q6YmcvJq'
    b')2mE+Rl?02PJC64u*C+Auo=7iq%%>dO08c&00~cD;Y#*?qeL@LcA~22w@{quu?n_fZ|;`xBS1y04}#J`WI#<X^_Uy2@(W!+dMJ'
    b'W03C^GdTIQLU$F-jstJ=M`9<<T38)@?1jB{364*g@6pOiu{<aQ<H36J(69pN4Mk)x5u5=A+AM7Us535*CN?)%LOh~CKZ<1W*!@'
    b'2t;|C!)u74R~0t`oi0C&I~2uBv7Q05`@j5D3S&0RE!=l`i}(=*2FC6G0A#IcFY6oxY>p0Iak8}u>uj6E#mz8Aj|!d(e(3)D(@4'
    b'U4*WXOc&!rkp;#d9{2x+2HLcS5fR9PlxJex>v7)RxCJo8G}Utn4xUzI}H}F@?saCxH>?Jis&7<IL{TgWT&I()e@<OB}=yt5PBg'
    b'%)bjxmH8YPZC95EG9Z$Zyz*ts)NZTisl-gC7F&|7mN7pzk_+T?|?Qu#A>ztq#CG_@1$U5_<6s9tMTumgR;z)jIWhG5ig2C`I)W'
    b'eHgh~QZ)O^^q?dwfOlWxl7!LWPg8+`5wC=9g>%fx=1`Q4Kg1Os1%t{YeEXk{(T~&Fm#3FU>#QMBqSZnVH$({!|?#q^VR@c=8R+'
    b'aL8Y;8-pxK$CdwylI1uUi(7nPuUgLn*kxhk<5kx4)iK2W@|6IFtsl%JUIrO_+Xz3%_;@F>WHl-NCBYdNbzjC;)Rn;`Rf6h7EnZ'
    b'N85I)GO!)8r^siRQv?PR*KGJzk(fXC@S6_n)nx<`iTrq2jEKYpht=rfwbu%A`2*hEI}0mR&X(&|uwFSgyc{@RLIWUr)PX{z{6X'
    b'*Z&K_`;|21k?AFmJ}`LA<*m}6lG&P@gXn_SI!gy>bJ=M5rH_{JE;bmJN$Q?;sdixdsL?4!%&S2iIA4Un%V7LHg^S6myH)djzs4'
    b'P@kFi*Fre2u>F|mQsHM@VKy3YEDh4K4fPAys)CqM%j;P-vo!yHaf7e4g0&LP?9f}#H=W6YyzOv@TxVruMazHG3<_m}^bN=szXd'
    b'(KM6e3~*Ft(196Xz>>byo`BmQMpXK>_$M00V6&PHLoipm5e5^NS(|%cNwjs|NosaB;5)|B8RnuN!%D_Nfrn7%f2jx?$6uV~R~0'
    b'vy|62L$`|Z3(L?rHT|CKW_n6VM}JvHfU5Oz1{NrJf-x#{-xw|f{h2E9n@Z?JbW*a`ePBvvAnE+gd1SbE6yhwb!vlUj6D^5>qrh'
    b'X+bk5YbIl@GM0A`R}2phrHG%G$`*(|16j+Sh$EP6Xisr_}tjhs!)Axq0rEcx(D3{7Hp^u>AlmRAzB9``1C!}}2=Sh^L3N|t`AR'
    b'#(__8E4{EZP!kfrxbw)9N&G700oA~UhiTGZ1$j(aN{2Y0{f2fz!@$)cqfD&`MfqTTj!>Kgq=3|{v$qG%J;q^CwqC6$kSv}Tw(('
    b'1W$8+yMHv25=<IHaEPP{dYP|*HWJlOMFiXU)G`XXxXeoDO^(XCE48m96@h6$ND3^CYSL`M5gUi6}T+uuUT#67%0tNT{Ca<rNqQ'
    b'a=LsF+(yvu?4Ek(J#jmKM#^pJ6GTTk8&p?g!pZo6IqFt)`@f9Aky!7l;(|NBKz~F&B)K0YRROnd`eB%n-ItXlT`jc%GvSaUkcQ'
    b'S987NYJIyw)Z<Y(*14v2d0Q(u>9^0&MOQ{nC>=Mtd~Rq6f-;j^xtAb*ytD*35sL55Oz2wA-RbYXs&3lp#oleczg)kKjgoj?Lgd'
    b'(ry4`dFmZ=7m2XJXB${shd&U&?gG=YOsJ2Qvp@l@KXGUfm(kH?)EWjq0Ppd%4obBuKC155?N*D~r?%q@HxW~G)&MOk)ER6pARe'
    b'h9SU42S#6zG3>r;HqNH5v3?DfVRYJpW7BCb!@0L5Da@10N0d{J|M4_ygAkf(*E%76j&-#WVcrxL*-m!0Q6+*rR!B2*a-=Xgc>Z'
    b'qwA-$!6fLfiMdSH+9&_8UXh`Rwy_|)2#hjf@p=DWWGqu+XheJmEuPclRB!gNy>%CedZeSc-|JB^ONv9QN{>i91efhd0k!W~_xr'
    b'AThzcZIa4b5uyR^tg!{jcze%q^@8@4L?9>b3nF_3&J@1@iNCu<#^o;&13DoqT`wtRys4-390<HxB{nA!G&8T<i;Puo7tkr4OTJ'
    b'Xg6a6v?p|WSw2!s3@H+z5aSeVu@z|!kmkT$@&VmRfk$51HYcHI{o}YeoR(u=9ADM8kebAr#`e=1YHl)1$&*G&sd8Ur3W_rV&Wq'
    b'9k+4)GLYuBq>UtT^U@8LW)*PDFo<Wlgap{`YM>#-QV-7>%UjEUOgu>4S04;#f$OPYYM9V?#tXt!HOyBoSyC(>ElUb9VWdE|U<)'
    b'-?5Gs~W7h{;EgpR%lzgs?zd?NKEdc0{2II+D$!ppnwd3SGUrT=1Nq8gU%lo+T8gikQ6)~aJ6bLACgkW3#ym`(+5cdB<NZfFNw_'
    b'Z%qmBW{64<B@XX32D`L3U;;GntG`aO)B1^mEAAk0nrv;CS23hsX(q%MGw_R-_Nw3<*5JL4NlfT1a{Dx?EkJ`WKWgYAsqu@Isa+'
    b'6UWAGSOe{&-PhuiZ`ve;d)&F3ZW#F64IogW2qL=zH2o)Rd(;+ixfk!Kd>FVhpK3Xa_t7*f>}K+3y0K?Tl^D<OkNpmcH#tsZn4O'
    b'-@TB_)S~3WbL}{JJr~K&l0z`&DwQQ7<6>ZpRFcD5x}AfbrXOue+_3Bv9Yqi_@hr6;bB#(b!!bQp5A-*w5lnk3cmY2|ndQ@S5+%'
    b'cF55pYMzqKMsmX&15ZTdVtt$6o24*&oF93{$&YKL(&00FyGoZbNd7xi(avBYQl0ssI200dcD'
)))
SUBMITTED_VERTICES = list(map(tuple, SUBMITTED_VERTICES))
MMWTH_VERTICES, MMWTH_FACES = json.loads(lzma.decompress(base64.b85decode(
    b'{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;9FE8-(3JL=m<swV<1NdwO?8_HEn`-5)>Pf^~f(CaeN2|IcuvTAu|2wJ1Z_u$J<VdoLs%U*2K88'
    b'ej7RBs!U1=a^`e|e}IyvBWVH`7+gJ9&*>e128=wVSOXhpK(}~$xyHQl)^gte-4P@R6H;^(X}@azJAh%7Q(tG*q<jCIa+J5k@g`r#s?C1L'
    b'Qr)NU@VmD4tMN5((RI8_w~i)vBrYGx!QUaAssF{g)2+EU^po<g>^H$0cgRed!4mlZ0rAD$*+$uxb4DM;QJ}8?puz-1N(O0*mY|TQpDB+B'
    b'!w1q4&5*L;8LfI~qO;$mTG<IDwBAnI$!OYgNJIYqTpB(4nf{1NrZ~1D{N3D8Ma$B?9nnZP<F_d3#b?Z$PyR0yXXX==#NaIKV|0q2^^{}S'
    b'xf!XIn(X5uTpk|ASRd&LQ~7qT)%0$b#}~Ff&h?%*rhLhpyL0_mxd~a5CI`&xtPqS8jC4kF(1&rcoj1lkblN)g@;Qzc##&q>E-8A>wrT!a'
    b'nADrV3k*Vp?jptGvAt6i$%xVD_6e=a+nzzT`l$tljl@4Xl$Ub0@7j7IpPqR*A4ZeM&_61dFh<q+7Mpz#UnpwtG9J{*joLZH0U_W$0H+9<'
    b'K1Pm6%j2Hv1}D^w$u0-M|Kp;^&?bGTS8&)XgQpniqDUaZsswpjZG5L;Am=?(`d%LVV<=R7g6{0iCM3fy@P4q~C02c31srk22fyc&``VH2'
    b'ANi<c%}kbD&$Yil>d<e8hC0F|GQKNno1?5Y+b>?YB`k^Vu1`S*#|T#6e^m^0lM0$qbP70TCBNg=8Q|cVl=kjo9YM^ZUZArF7)YDGJif^S'
    b'B!pR;;?U&YnGvD8z|U_K{9l`6(Ppsz5!Xu~n(rHC65@Y10P7qTg}O@;x%<N$1@TBk*1q~+#h!Y#6cr}2YOsh6Z7m<Lzh4MN6br;ZpV+wX'
    b'm_;6ty{>3z-$PzTIp@kSljDDL{o3kg9t(Fq1WD3qt1suYxEg>z>tdrX#=7=6q-uYzA0K*OG6?0OTqi7-DWFc(CH6dA@kt@?!B^eN{P-hJ'
    b'wVG41Dv~Z=zOpjLrE5J4zT|&9@oJDE-S)C;OSC!X3Bo?C2qeYvh|iZ|1?OpW06x2OW5Ed-OY_pf%!7Cw{KuN<P6dJ&;fw{l-$&1{ELDIw'
    b'VgZyd$fm?~m@(0;T?xL>I3<gIYsJ)}g-9;(gzcBcMY!YVM30AaXctHU)<7<hjgGX@zmnvt=5QP%NT;`G#CGj2n`n$2nAJBA<`lV#kAOw='
    b'JJ@c6-AWjt7GUeIB>SP(arF*`#;&r#7u1aOzeWQyHK9JmZ-n5L<ll>6J*?%1Uplrpx099E_rZZF6H?p}wL}BgVb_`%Cd!k}(uHwIxljyB'
    b'GPTHc1?~?(l2IU6{>)`4e8ga*nTe(G_a!)^vDP%>eorJgE{AYij*9p~6}b`bOMkRf7Caf6dYm+wZ8P|!Tdacd9H32*NL!Tl<HAsbbjoN!'
    b'PZwgs;bQB2BVu`J43Qg^|LxVIO#`P<gZLu)Ium05bixQEvd1SWjmzQn*cPElnQ!{o6{(I!;~@EJu_xEL{ye0%-~+qc1H3-Aq(4#l8l}=^'
    b'?J5<W$_)(oUqAKV>R=n+*y+y3Af>H5?gzO+0T60C(5bN(KLOB&hvkTw#RRKQ$Gem2(HaGxk(!uZClM(E6Mr0aJA$6`Vuwb#O*5`QLgW0b'
    b'Dv9wn8m7v!`JyL3-dh<ou+=%@!KDzW{5@~T%(=Gbnz*6%LD4sR_2CfD5?pOD*s5RJx~8iAL2T_tNCs1EB6>ql=gXrcn8&QsveY?Tp%9Pd'
    b'xLkvpd%|^zW)%`m<a*-hcm7U-=vAGPa;QHz6I6r}UiEIX7`iO|;Xxcyl9ZF)`fU&Mc(v<vXe>IPA{`oB{5}B0EH}fyg?F($F7FErRN^Ki'
    b'>ihr2i0o&)#QpPsyyYw=Y?dTeYzTgY$4Y=ycLrttYnHB+7pHR@L8<+%Jq*u&oY{41D`d!gB$)#A?4RvuZUaSKr=d{7T}{9igSmL|CQzb0'
    b'(4QzjoHS(mJlUC-shNICj7*4UPRyAJJYa|eW}s7BcCzoDCuw!E6?Kf~w9b&0K|oS&xwSj-oPr*P{Pptud`F4b3x}5}Sm{mnf6qK(9HDjk'
    b'v@Z9e&O&QCxmb56<YczY)iFEZLLj>5kG8DDfl7((fRrcBIG#m};@O{{#Hbc2484$qPg`>XS_PW_M>&I$Y7#bOCf<ofo^}m~yA|+bj8}Xq'
    b'bHa@BWrwjEZh}t}rG?q}uZqB~@{Om)I$yic2k`<Cny|bZM(bXUQBd&nEHpcyuNq0)nv8#~vwaLiu`7z>AO$j_ZGMlVle?%ITis%+eIdwU'
    b'?f)urbbdTKt60B=n0uo6Zt{P4f2#~AhyGMmHwWLS$#}9OMm1P@hcc><oSSb)IhzxH?HrYPB4G!;wB)5<eP1h>)m`R9%L4Ma-p@scbOF=e'
    b'BKIuc;aHJD0Wl7!^CJo>+Mc+a&#-E;q2LX9H79aiRGKTNw?k~cAr~ui<Apbe8}e<`U!TxwIv}t9YI!`qB<%pk)gNBS(dQYSo>$6A`)OfC'
    b'X&ZXT`06hGTbS`J?52ht_)@mqoqoPSCpm74g9qAnZGv<$AQ_9zoRBTf7?}<O3;JZQWQWUmf}j(wbOzO#X+rE^YoJks^On+%eO+dLUXK}('
    b'kf2wI%~pRel#z|qVoOn!h%vB$7ZiXuRO{;9ly!E+um$`AZ|!t_)*Fp`;!%LZy&4z8u2~6{yDVsef8-zsQHQ@ocF#&cCiGQGDEXyP4%PS8'
    b'R(bChJ1j;#t|y@*4B0}#Cy?JIfj%l*zbBxq4*@Py>T1J_%c8Qm!twBrqHjEq#azUi5LKXt|4wcI<OR}<5hC7bRXZO0<C8XnWto{~e;c$8'
    b'EMB$mu!30Qx5!jS#MP;!VmdafgP`*$akM=T>cx&dA;j2)Fn!F|+ZJML8<LU22)Knd=zLv!z;`BauFqFK?8{I<)DO<gpsY#s9j*3qm$T02'
    b'QVh9ai<2|H9T3MxYvMaq>H39Fjj1r?)9p%EY~9UE*SL?iIjqJH0vNeCyb!oIiey}PccQ3YWEct<EA0Yfoxv5o|B-pkMKyp%%H?!UFb6N@'
    b'gaDalzhece2{3MwH8nQI(+fyIdhz7ML&S@FB*ETWm6)0$2)TsrcA{{dx4+`AR@NPRGDrEw3{?10>;(|~QC=<af#>foQiX!27%bS--ivMu'
    b'xeO!Xzb_nI?kEQ>yax53DxMZffhE7a!Bo{a^o6#eevP?-z<j^w(`DPoFd?^fp{i!)|EKmAgkSJ%ezQ!CVFx>t=8fT1mL2GT5sKY246Hr&'
    b'zi$_c#?=0aK^s^|!ngfnO_rDZ5g*nu&Cwu1zx`_p#PK)h5bwlGW;9%j6q|p%N><w`ijagMlW|zsj<E&<%+vW3&{??W7;p)=jT=_V5`Nci'
    b'cMzvYbLTj9uhS82o!Y7^2-b=A<{n&}&^OO-ydeC12z~C>FO6aAZ_*%Rs>{-D>XX2oGSyL;8nfsC>bi_TH=tKt!j?m<V>!{ta|^(u=3Yw!'
    b'?<dG~9{|41W=MCy0(jKLoy?VnF1+SUM%|V&+jq;AaeeaL(81v@Cn?bbY|4w_9y%T_Awe$jaAO+l+R3XudNG)kOrULedF<ee2~t)bs~mYy'
    b'e6bUFqgT&fM-SBN%4(g$-f%tY9HQUETdAlXb^miMeYi;aqnAOd+dLKwRrTvT34~){Jih_lqWGs*rwhj@0uvhkje<CYP}!yAf<Fgo{gmu1'
    b'jw3b!;>Cr%Cdo;eFy%O!Dg!<#X}v6H30KBu{a!1{ws4tmCmsO$n`q-sc4+6hM*f^Q@XmPLBXIsZ^pu@(i`ZUO^)qcbO$--lU*Wo_0&8b('
    b'-;SuzWFaaHq@Ymx+UbimOjkisFZsnId}E{b0<ot0Bcns!=-D_TY~*nP0}(xpexs3GhSq@GB4D1a)vfqI2uqeZ#ZuJGW0mGtEM+Vk19!g)'
    b'V2Iz;L^5IN=Lb`S;BDeF-eg~>Me%Tw$@^Dkld|2RB#fYZT@FW-Pq-DdoIRlN>Ad1UO$@hz+Hw9lM*dIpJG|xg6u{S~PMD^gZ~p+sF7x)i'
    b'fP~U{Jj)n%wnm#-8mb$-W2o+d9V)Bzs(MDA;EF8+;e@F`YxeBfp{$yQ1tIu&m@3tbq>0VJj>^>v&9K~xj)otU)G5o-PE^83<|*#;RPE(`'
    b'{w|Ny2RFWjo9@#pKiD#3BdJ(5y9)=*q{0m^H_?|_cL23_%aDElk^7M>pVZnG5>XlZcx4Bc_kt|<YYBl^M%k$?V2@fShw%;-9oN;Te9&ZH'
    b'@DB!PSM8h`LB)lFC!AhU&X2r4*SR3TT$y8j1PAQdXk~;^m<tb}Xz4PI&D#2m<*=VI##Axp9<+Dqy8J@%J8&Va5iM66xXrR1mdf~s1&|*`'
    b'@>71RR(YMW|GF~={3rXTohw?*=<uDhoc8Buo3Cw$8!-vM*f{iH1yX#1U$ws-4s^bTREtE@+O|MDT7CJunbyGI{?GLq|H>`xi;XX@zY%rY'
    b'1wvqoM;w_gd#c1MXK<L#H$7^|-@&KN2pzkx!5YRjV3WISAydcZtBbQ&LKh)rmWrziqzRJSYdRVs#{iup1*+ty!W1m4Q9%%z969gKA%Jfv'
    b'L|mk0k3HR7iNb!wRFf)SN6c3_u0O#idoD{X5$E7?!{mD4gWgL%ssFTw>DCmCml(p;ID0=R1is?cYikAMf<+5zg||%A$THO?7RwQLtXf>L'
    b'Fxr@iv&qJUgU6c$qa2;n#=dW4J9B7rY_!@c;bWEjkdC7)twG&7<{PWaf>_?@`HXJ02Lh*8se<L&Y>NHS4B0-wq%F|a5)zdEN}WTN=*vz>'
    b'18IWj`4hR}G`P|msn@!0g5dJWphcaQcB7PCXY_w|%r8*4YM30$I1V!)XPD(kE}dJ&D=wM70V&X@)OWcAxd4To<z29BO~ao35|NiWKts4#'
    b'+#cn96j4WtRW<0Xcag2xFjAt0xD#{;iV$#hmC5KXS%*qq1*6-u7&Rz@>cDq787fmI=~R|{m@9cyryODg`DrGAn<m)JD?}0=%RD|iEW~JG'
    b'k1{75aQ<g5hiqq_f}&Ek3h)+drJxBQd-mwWo-0V^{)reCpg>ct8$SHFxni@o<t;^jAT6B%VFdzj4B%*mM7PXA-&k3aHrb}F!ATo|p_B2i'
    b'E{fD7euYJe2k<3jUHw%j8JaaIOy-Tr>iUEt*#WC~*O%hHhb?eCX9z991wG@860r1PO%M<Yeqd8x`sia=J+|ma;#pm1R4H)y$Q8p&_tv#N'
    b'4K6e3q!qM$alf;HMVs8gzOeSJO@2U8r64N(>RNqI)6+-eI`jlAL*84mmg@OQ$JAC5JY4B%h;^W}Ycjn~L@d{wl!~Cz+6wKlzKpddtd6iL'
    b'k!aOvIjdUb-^ugf5K-WyhzNY_-ZR)PlY}n5iB{klqDXefp}p)wG!$9PI;*hi51Xpdw1qPD)O-s^5p+=Qc>5va@*W5Zb=ooKN%w;UR#8Wo'
    b'mWS8n%TNtcQIRA9Do&@RTNr!l+7nNl5yBU6&5A?(;aoqGF}f;LDQ*VZkCLlB%?}8{5KoFO=Fx>VtgHEert?BfXZ<HhruPuI4|pxsWl^|('
    b'aH4~Uj%7nv&nt|7*<)H_hC!kD7hx;awV4#$o>4}93=SX9_;NH&lU~4GS^umKAeAB9r+$du2ucXji0l6+TjTU=CyK*=vI$tZlk_~xw?*O{'
    b'BlG1kpyCb4KRCEJyCu;%Qcha0YxvH}l}>^Tct4C`9Oj;88&I*;5hk3KTPt5Hx|bS5_yfvvAKa@+1S5F0{APjo;sS9UfIccz`;yyk-t;c@'
    b'Ad008GekWP3poNdC*|7s=sd@J)jz|#LetjgcY-FEf-y;|PPIL42+jsKM9?+c@I-pAP83*Jw~^}f>+;v{uN0n!X~TFm>~eU4N>*{N@P6EY'
    b'`j9HIq{xNj7ig50xy>9{_<E4Nnb8@;fi((+rEns5jO1Gv6SpsJQHA<ccRsNBK*KERFCpC}Z+}6tox&#V_?_KFMM=<frOge5_bsB09Ma=t'
    b'&Bk^{fXKX=aDz|qedKjN?+w3Bb-s<=;cfSPBsOlJiHd^z!<Q`!$im@bik(dU^V;>sSg$B`E4WbrlgNHFWi+a8SI}ZY#VljP1Krq45ol>U'
    b't&h;$J~5iQoMhz0L9oxxdQp4cr_Hj8@(1V79nHnuNF@<zbEMMicir8CORwegZ5PP5PRLexy{9nEn`b<WvQpls5vjc1U#KhbGZyEbBK^*8'
    b'B)O9DEMa8i6}h>g?C=r(JdFY9YAvO_duDbtk7Q6_{u^E1AOX`1BKiORsUc~aV<+ul%{I{r*_}vA?tGFiXlQKgbF>NOSo%;1uE?QMuivA6'
    b'6lmU=;8Lv>G;`)W1Qipo&*io?*!U4$t<9fHH2<*%c1-$m=w`zcZg1U9{st)>b#|(zTL3VYusx>@!`tqK^w;!b888`I1;Y_2b{}xF!d>s@'
    b'FXwfqt~m;ODIX_1RwTbvvQmoAgu8Q-)~POo9*)ffz4)oVDf-Zg>(~*T@W1yO!A-WH#M_TZst|s030i|8aWoRv?uk*6dtZ|(lwMg=8&!*>'
    b'Zy<U+jZpXszAUyK+N&uBllZ9=F@Ix}A7#`>u@=a;Qw3<%(%j#0P$e?9QZAYk{O%_u8->@UuLyQw!xs%ZC=oMF$)j#s=@7AhDRtf0n^o?6'
    b'mFE0!xsC<j3tzoMpmDxkR*oNIwj4Vo;EiVdgJSwAMJk52^=U4Pi#bMn?U%TP&k_TI#vsFWf)hREYMrYOVlM5%u)xh$QJwIYtxGs8(Mv3w'
    b'lY`8X9=a$3)JV>yf~d)w?4bUmIunsQ)ivIBn-T-&_uoG3P1A20T>H}THDl3I5qJ_~H>&Ts8Fn0k#km)*4B{0`fqvAfgIX9vUfw9d93kOg'
    b'66n%q=_bdZf&9G*?8Op5DG*um;*U6JgcDy&bnH?i`-24wjaBb?R6u|#WSX}Dn?6!x`GKCwxewi{CY>|?^gI<nyB?EmZZq|J2+&}sj_G@!'
    b'+RP9jLffL6SVg~fmQ_{y8Y4?mBPlDNzEtY>;h3=jPixe><<yl5sMKzhe?#>=)<bTqE;o|pa=t`i@lIvqWmhawPtNZqBKap4J*9OQGD!gD'
    b'o~_$<6B}N$I7xL2(*1I9sIZG0ax8md_HA?$+h1hiksZ(3G<{l!IYd%L+9a?MzuYy(D0iAZUN-dRr&@PUl)hVN|EQu9G69brkxLl=;-)?Z'
    b'D4DUM6m-fFhQ0eugFH22l<4RW#v!>1%F;=o70=D~i?^{VEvylr_;3$`3p^iV>osw@uUb+&aeff0Y-k0s<I-rTQ}-@{(R{+3D0mrvG3lwr'
    b'dCBqK8eUWKP+!v^Pb4)$u2XI;B*+BJ_A`j7ihDwji9X4t=b&Bso><uJg60CNWLMdMwq$U~W%V1KYT&ui-~>%$SfUvL3@q9<<Q=^E38i>C'
    b'@a8P*bDqg!w6rxlaOeX+O#-jqbsouWx+LQH9ma1^+_C!mA%bsP<~NvXbR8HY30@qrod6XD!><x3I)zKKv2}>KC%^8->c<6!YDzyM1ItTq'
    b'$tV}$>DP@!g|tfSC{tsUF4}MIjHIgqYJzA2Gf`jw6a<1D9<ZR4ypECq(8Lr6$zey<+rn7{QP2wg;ER4Zy!_=R>A9xmK6v~-e9eHffoO#J'
    b'B5qX9W@9{O3f!-c7b4AN68nBhrbuq81xn|%s`a?&lDnbsx;Fc=kubN;8)>PXP>Q1?F_Z=)22=T65Ku3|4*B!;e*Fariek*n*J=$Bcv<t@'
    b'H0d+_kn*D%u{t+UuwrE~jGD~0ADYKyw3_gbm_0VYQFPa}UY4P;88&Q84g5(uBR&<C*5NolY>6lXkd4d5QhYPG6(NPtqA|SX833ug*en+)'
    b'o~bTy9Mz%|2k#z}N<%4BW>0F{|N8KD`Ze@BQ1#5-w8siYy4h)P=H>0q@cRy9o}xVmUt14;RHP}OON@n?jAOvk=tgqA^l7B<d)B7Dd>HVW'
    b'hI*^5wRr@M+{q8Mo)e|~Gy6l6O*u+ou8mOV(HF++s6>cFY?iqWFdEfXH_~|Ypt&Q8tqhL}s(%$0Hsl>IzJ}(tCvek-Zf(q)Kq~`8M^h7('
    b'aj9hHn3Ck^5(;zV?|8vk>b53C$@m)vx8pq)5mc&K;m?ekmuiL7bfT}Q&c29LW5Hv;?GL1g8w0N}ysnN5hI(YU{Q$E1zyIr+>_?(VQ%88M'
    b'&M8rne=c{w6v(Gn;hQ=dUB7oY4tK{aEX^gN$kYK!us_4wsd5xXpe)d#$whGOtPh7F=mux7x@m0$FBbwQLywy75rV;cmo?QN+6Ay03QA(S'
    b'U_3R%HM3pg(oUx=?dQ6mvZw(g89n>d8J6RH)OVxLAJ*8t_UQ_OG17KzRBC>STYK;2@~BDf_IH4KhM6{RGdOYgKdTK|_Rscr(7G5Tl4pIX'
    b'^914H^etz^I+d#3uet9ZQugeEZL<)f#1zT@(}v@2O&zo&l`YEC=x?o?mHU3cb}R<^;2zplC~x;|7V~gnzzWR@Z?O2eAN|J)j}{%_l10^F'
    b'L>>Sj>u3cGBEpkjGdBUj(Fw!`2l^6bWYQ3Bljjrj0HG1YI93b(YCgTm<_#=o|JX4xUIXZU?C7^^Df+*;+7jS@W}O#+6On8&%2W3CqfuZi'
    b'@`jhBpdC;Hy1=^^qs&mWlS_=k`TEX(Gil$CQjnhzCO+fuQDx4EZA^}Pt6F7r*+s&h#K)X$ez9ZWdq^JS>=RNI1}T=XbgwM#enx$V>U!rh'
    b'aY0sAb@usj-=a4MSAYV+o-jD=`sVNlWfWld&||@}vmL6}@rU&cIO$q<cp0$RdOk5UHm>~8Ih5KQv6_dflnsMHoIvGb1(prG-6ABY(oAg&'
    b'!uenp1RGL-?n>44AX-4I=m2c{lnj)gx<tvz<hwJK@7yAp2cX4OwE6=O5pP<v=a-slBZj|B<6DQx$v@`@B|`r`j32m_UYJIP71TsGI|-HO'
    b'wWv8iM5W<@AoVS)dX{nYAD^Y4PFmIwK3UBvkg^gsyArwLA&a-~N$^fNHy9GdIg10w4<1U~3_Di;uFVVPd-TD}yE!Q2o2FIzEcR*4pg~2q'
    b'XLGG{{A+N$T|>pg5_b+Sv1N@t`XTu$x6%Z$ROY;}M8YH3_9FZtjaKQYDH48ae4mEZ{_*&E@T4en>W9KDvn$8ole}GjLt>Gt340U8tc`@6'
    b'fsk2*1?AbRLZ(Eb0S{926@EwnSveuOmHNu7V1}T)c+ezg{iI=MD_^Mq*r`g0$QB&dRwe~oOavfKJ9P|%_rOg+1NG^ON?Kd<D^SvR<Ot@b'
    b'OS=Y;BaE6<p<y|rC0-v|$8fujX?+#!hjeEM)ykdi3K_5b=(kbAh$cjr7JqX#IfexmB(2WcH6H*aU<SGOft!}>@W$+xS|T`+K`jsJ;U_=y'
    b'mF$Nv^HJ=6@yT>*&<`;!rJ10C%`%+LT>7XaJ|{}aDQOLEn5w<fXeMGlQq8G2RxZ&1Z>AVZJM$qAb|h3i%~=VAWRrp92T)M!O)NAJT>r4{'
    b'?LI+xV#Mhf&_qGeoA|@gl)p8Q^V@77urmVGsn%5WvECb!BTth=re+q5_srrVJ2x9=RTv!c-)I>#&#744eXz9WXtRKLWb3Y)C7Frx{|ht4'
    b'TxR*JVPp8}*n@n)s1n{J3rV*U4|1<g3I{7N#xeXzNl(rkKq9{%y@PA1V*)ZV2y4Ulx8YcRq+f+O1?abCrIIvCAD43h<d{Tnqxv-u=!4UY'
    b'>GHT^lXFUN371Y{%8!f$9O`Gq!8_k-FcuivyT6K3>>b1vME#+rjC|@_*mE6N;Ll>=ZIj~7N+|Ye+)i_t&2wzYp15X(Z3TCYIZQLUjbp=-'
    b'A@;-e1sh%agMr;^IjlBkZX+Wp%Y&_E5vQw#PMB^+p*sC8ULPlm8SVC%{j6b?EBD34J6v2Q(nNRia9~040UVJIIq7TRELaVbRK^voSaVwc'
    b'$nMKinbrtCc?}`tjl94)L4ipd8t(5>^uLx(j<c=q(*!DsRH+F}XW6&`hda!W<JcqxC~tHhc|%Sx9Hz8i@ZLr+ooHL9m6n_uQqKH0Y8%Go'
    b'Eh=4`0-jQ4&CiTcryNPGE)94UqCJCE^krIc({F#G9(d)Ae3Gl{%Ug75Wr}=tTrD~8ebQHGtae5ND!{=WGe}x35>U>3^Waq|P0H7O@amG9'
    b'P?BR2aWIV7-+7i@bN?`RaVp1eE5tSU6?|?2u=UQ8`I`?TH^C&5A`0afBBb3>j@Su?rJwi~yKz)Bf%FHa?K1~7Wj3mTOBcF3i{&}#BUJu@'
    b'%qRK)9}Zh=%(;C$$EzL|s?ZO(D7PuoP}`VZIWO~y0c=v)W&hZHmZz4Mlv1^1g`35EFtqe5JNnq>a8)A6tg>=B8Iv4LfiVdW@pcp?mnslK'
    b'K2FOP$JHtvALzT}uo;8qg3b;eaX6N|O*0OQhHIK*ma1*t^8EBWv}p<rFwOreVW(vX=3_9fjXFT?mAv|y_Fq-ZP1oMWc=iY`jql6Hjq--6'
    b'L3OcX2=mZ)UaICd1H+*cEhCp4Cb3Nbx_PVE(6hQY)VWp%dhNr+f*p08^m(#zKF=2{Ea0q&9b^J>m;MLT<}6<Szg(SzM!$fo))k5FR%%=u'
    b'Z4r__O+_0AaW}G+XKW8Rrx+ST6Ot~_raa(hKfRnZj+7?`fe1EvbuF$*Egwt`qRuHifJJeaE<RHqa1J7SH%X+2*S_+0;=RkaPP|(rqULA9'
    b'pFTe`2AJ9yizDzw*4D)CK;Fza&4R{z?@3+lf7W9aj0jUxAVa6)(g*K-gtL3k=l@LFj(bJf^-hvBQfurrC$*=<`<5oOsM)S5KS`)Js6WHm'
    b'Weo^7C!slRH4@@7#o^8)OWCY@(2Co;&|V|%sa!4SKTYTaS^x5S0MO&?&itD=z5?<UU%&Ul&fY@p<&Id;wZjIzhkCx@$ZcbZoYN=3p@e&A'
    b'zL?Y2m5WD_^|f-u4&49MD$2-&A}vPJEQDp{d7M3vC1!Xqu4Yb;r2b2|Vt6cF&$Se~mK7~og_w+DYj=abcu1U^mt7K8+-B=~cF}RqN{C%`'
    b'9#jlUbiyYK48c>I2Jd_>bYA?3GXFbNhLR>>=MxVpNKrkVgqAMp21y)N9gY*CqgGp@^EyhTafKy}3V()8khExtrsbZB5pyaisVV8hD;m9I'
    b'xS+X~MVjP?E{{?D_86u&2h%Tq`gpSc%SZrk()ZAr*(nV=9jno9?&l(I?-Cncgc%vk<?jFs_`c3zij^t?-Hf~T9(voR896|QZ-7W-aos_S'
    b'>q2`=q9wJ{IH_NC!TY1kVL9rgn%Qr>1Mlk!>5a)r)@0lX-!4)G9?NG<uomd4?@pl6c;ZT-N!#MF!Ilo)1pbbF+Cm{s`J_kj8NGXFl=UI*'
    b'-BM?7fACyoUJpVlW6Y>M#cIKutDCl1R##kxCnyXYT>uFRLQep@HGWJ&U}02Cq=8(GYmT>L)ILf!nNid=%i1H?Vwd<D-ySya`W*_Qo-G>o'
    b'V?;$OeuIMu9H{v~%&6Gb0&gF+W^Ip88hHFf)f?#g+Ej0nH)hjX>Q2r3JI0!WX?F-d<!S%`JEPDP?|BP#00H|&)wTfub`VkJvBYQl0ssI2'
    b'00dcD'
)))
MMWTH_VERTICES = list(map(tuple, MMWTH_VERTICES))

def verify_monostable_lower_bound():
  """Replay drdedge's nine-facet exclusion and return the lower bound 10.
    Source: Left to Solve PR #224970, f9402a227733f0f43d81e3e8338ff24342bb8a4f.
    Copyright 2026 Guillaume Baud and the Left to Solve contributors. Apache-2.0.
    The linked upstream README supplies the derivation of all Gram and moment cuts.

    Modified to keep all checks active under optimized Python, isolate the lower
    bound, use the published default flags and reproduce the original numerical
    warm starts byte for byte from a lossless column encoding. Exact replacements
    are provided for 23 Gram leaves whose 24-step proposals failed on NumPy 2.3.5.
    NumPy can propose additional rounding weights. Only exact integer checks certify.
    https://github.com/lefttosolve2/open-math-agents/pull/224970
    """
  def _check(test, message="nine-facet certificate failed"):
    if not test:raise ArithmeticError(message)

  """Exact replay of nine-face moment certificates. Compressed fields hold integers only."""
  import hashlib
  import numpy as np
  import math,lzma,json,base64
  from types import SimpleNamespace
  from functools import partial
  def pack_0(_module, M):
    return {i: int(M[a, b]) * (1 if a == b else 2) for i, (a, b) in enumerate(_module.tri) if M[a, b]}

  def cleaner_1(_module, r):
    div = _module.math.gcd(*[abs(x) for x in r.values()]) or 1
    return {i: v // div for i, v in r.items() if v}

  def dot_2(_module, c, d):
    return {_module.nt * k + j: v * t for k, v in c.items() for j, t in d.items() if v * t}

  def t_3(_module, v):
    return dict(v)

  def variant_model_8(_variant, _module, j, name):
    if _variant == 0:
      idx, branches, first, full = (278, [[0, j]], False, False)
      configure = _module.modules['moment_base'].configure
      branches.extend(configure(name))
    if _variant in (1, 2, 3, 4, 5, 6):
      TREE = _module.modules['moment_base'].TREE
      idx, branches, first, full = (TREE, [[0, j]], False, False)
    if _variant == 7:
      idx, branches, first, full = (279, [[0, j]], False, False)
    if _variant == 8:
      idx, branches, first, full = (283, [[0, j]], False, False)
    if _variant == 9:
      idx, branches, first, full = (284, [[0, j]], False, False)
    if _variant == 10:
      idx, branches, first, full = (285, [[0, j]], False, False)
    parents = _module.TREES[idx]
    if _variant == 1:
      mb = _module.modules['moment_base']
      mb.NORM_SIDE = int(name[-1]) if name.endswith(('_n1', '_n2')) else 0
    fs = _module.rows(parents, branches, ordered=True, minimize=True)
    if _variant == 1:
      if mb.NORM_SIDE:
        k = mb.NORM_SIDE
        _check(idx == 278)
        fs.append(mb.sum_forms((1, mb.dot(mb.vector(k), mb.vector(k))), (-1, mb.dot(mb.vector(3 - k), mb.vector(3 - k)))))
      if name.endswith(('_en', '_range', '_box', '_n1', '_n2')):
        ancestor_forms = _module.modules['moment_base'].ancestor_forms
        fs.extend(ancestor_forms(parents))
    if _variant == 2:
      ANCESTOR = _module.modules['moment_base'].ANCESTOR
      ancestor_forms = _module.modules['moment_base'].ancestor_forms
      if ANCESTOR:
        fs.extend(ancestor_forms(parents))
    if _variant == 4:
      if name.endswith(('_x', '_y', '_z')):
        probes = _module.modules['moment_base'].probes
        vector = _module.modules['moment_base'].vector
        gd = _module.modules['moment_base'].dot
        ga = _module.modules['moment_base'].sum_forms
        for ray, p in probes(j):
          for k in range(9):
            fs.append(gd(ray, ga((1, vector(p)), (-1, vector(k)))))
            fs.append(gd(ray, ga((3, vector(p)), (1, vector(k)))))
    keys = [('X',)] + [(k, 0, 0) for k in range(9)]
    ijs = [(0, i) for i in range(1, 10)] if first else []
    if _variant == 0:
      xs = list(map(int, name.split('_')[0][1:]))
      ijs = [(0, i + 1) for i in xs] + [(i + 1, i + 1) for i in xs]
      ijs.extend(((i + 1, j + 1) for i in xs for j in xs if i < j))
    if _variant in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10):
      if name.startswith(('f', 'a', 'm', 'b', 'w')):
        if name not in ['first', 'full']:
          xs = list(map(int, name.split('_')[0][1:]))
          ijs = [(0, i + 1) for i in xs] + [(i + 1, i + 1) for i in xs]
      if name.startswith(('m', 'w')):
        ijs.extend(((i + 1, j + 1) for i in xs for j in xs if i < j))
    if full:
      ijs += [(i, j) for i in range(1, 10) for j in range(i, 10)]
    for i, j in ijs:
      keys.extend(((k, i, j) for k in range(9) if k + 1 not in (i, j)))
    if _variant == 2:
      CUBIC = _module.modules['moment_base'].CUBIC
      for label in CUBIC:
        _check(label in xs and len(CUBIC) == len(set(CUBIC)))
        keys.extend(((k, -1 - label, -1 - label) for k in range(9) if k != label))
    if _variant == 7:
      append_keys = _module.modules['cubic'].append_keys
      add_rows = _module.modules['cubic'].add_rows
      append_keys(keys, name)
    K = {k: i for i, k in enumerate(keys)}
    nv = _module.nt * len(keys)
    eq = []
    R = []
    pos = [{0: 1}]
    def var(k, i, j):
      u = K.get((k, i, j))
      return {} if u is None else {u: 1}
    def add(*ws):
      r = {}
      for w, v in ws:
        for u, z in v.items():
          r[u] = r.get(u, 0) + w * z
      return {u: z for u, z in r.items() if z}
    def total(i, j):
      return add(*[(1, var(k, i, j)) for k in range(9)])
    identities = [add((1, total(0, 0)), (-3, {0: 1}))]
    for k in range(9):
      m = var(k, 0, 0)
      pos += [m, add((3, {0: 1}), (-4, m))]
    for (i, j) in ijs:
      if i == 0:
        identities.append(add((1, total(i, j)), (-3, {0: 1})))
      if i == j:
        pos.append(add((6, {0: 1}), (-1, total(i, i))))
      if _variant == 10:
        if 0 < i < j:
          pos.append(add((3, total(i, j)), (-4, {0: 1})))
      for k in range(9):
        z = var(k, i, j)
        if not z:
          continue
        pos.append(z)
        m = var(k, 0, 0)
        if i == 0:
          if _variant in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9):
            pos.append(add((4, m), (-1, z)))
          if _variant == 10:
            pos.extend([add((4, m), (-1, z)), add((6, {0: 1}), (-5, z))])
        else:
          pos.append(add((4, var(k, 0, i)), (-1, z)))
          if i != j:
            pos.append(add((4, var(k, 0, j)), (-1, z)))
          pos.append(add((16, m), (-4, var(k, 0, i)), (-4, var(k, 0, j)), (1, z)))
    for i, j in ijs:
      if i != j:
        continue
      pos.append(add((3, total(i, i)), (-10, {0: 1})))
      for k in range(9):
        if k + 1 == i:
          continue
        for t in (1, 2, 3):
          pos.append(add((1, var(k, i, i)), (-2 * t, var(k, 0, i)), (t * t, var(k, 0, 0))))
    if _variant in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10):
      if name.startswith(('b', 'w')):
        _, faces, num, den, orientation = name.split('_')
        positive_side = int(orientation)
        _check(positive_side in (1, -1))
        pos.append(add(*[(positive_side * int(den), var(int(k), 0, 0)) for k in faces], (-positive_side * int(num), {0: 1})))
    if _variant == 1:
      if name.endswith(('_cap', '_id', '_en', '_range', '_box', '_n1', '_n2')):
        scalar_caps = _module.modules['cap'].scalar_caps
        pos.extend(scalar_caps(keys, xs))
      if name.endswith(('_id', '_en', '_range', '_box', '_n1', '_n2')):
        more = _module.modules['identity_rows'].more
        moment_base = _module.modules['moment_base']
        pos.extend(more(keys, xs, moment_base.ID_CUTS))
      if name.endswith(('_range', '_box', '_n1', '_n2')):
        options = _module.modules['interval_cuts'].options
        moment_base = _module.modules['moment_base']
        picks = moment_base.RANGE_PICKS
        _check(len(set(picks)) == len(picks) and all((type(a) is int and a >= 0 for a in picks)))
        opts = list(options(keys, idx, branches[0][-1]))
        pos.extend((opts[p] for p in picks))
      if name.endswith(('_box', '_n1', '_n2')):
        box_options = _module.modules['boxcuts'].options
        moment_base = _module.modules['moment_base']
        choices = list(box_options(keys, xs))
        picks = moment_base.BOX_PICKS
        _check(len(set(picks)) == len(picks) and all((type(a) is int and a >= 0 for a in picks)))
        pos.extend((choices[p] for p in picks))
    if _variant in (0, 1, 4, 7, 8, 9, 10):
      scalar_rows = _module.modules['ranges'].scalar_rows
    if _variant in (0, 7, 8, 10):
      adjacencies = _module.modules['moment_base'].adjacencies
      edges = adjacencies()
    if _variant in (1, 4):
      proven_adjacencies = _module.modules['moment_base'].proven_adjacencies
      edges = proven_adjacencies()
    if _variant == 9:
      edges = [(p, q) for p in range(7) for q in range(7) if abs(p - q) == 1]
    if _variant in (0, 1, 4, 7, 8, 9, 10):
      pos.extend(scalar_rows(keys, edges))
    if _variant in (2, 3, 5, 6):
      if name.startswith(('a', 'm')):
        adjacencies = _module.modules['moment_base'].adjacencies
        scalar_rows = _module.modules['ranges'].scalar_rows
        pos.extend(scalar_rows(keys, adjacencies()))
    if _variant == 2:
      RANGEPICKS = _module.modules['moment_base'].RANGEPICKS
      if RANGEPICKS:
        range_options = _module.modules['range_cuts'].options
        opts = list(range_options(keys, idx, branches[0][-1]))
        _check(all((type(h) is int and 0 <= h < len(opts) for h in RANGEPICKS)))
        pos.extend((opts[h] for h in RANGEPICKS))
    if _variant in (2, 6):
      PHASE = _module.modules['moment_base'].PHASE
      for k, i, j, num, den, side in PHASE:
        _check(0 <= k < 9 and 0 <= i <= j <= 9 and (den > 0) and (side in (-1, 1)))
        pos.append(add((side * den, var(k, i, j)), (-side * num, {0: 1})))
    if _variant in (2, 3, 5, 6):
      CUT4 = _module.modules['moment_base'].CUT4
      cap4 = _module.modules['pyramid4'].scalar
      pos.extend((cap4(keys, spec) for spec in CUT4))
    if _variant == 4:
      scalar = _module.modules['pyramid4'].scalar
      moment_base = _module.modules['moment_base']
      for spec in moment_base.CUT4:
        pos.append(scalar(keys, spec))
      if name.endswith(('_y', '_z')):
        cap_factors = _module.modules['phase_caps'].cap_factors
        pos.extend(cap_factors(keys, branches[0][1], parents))
        for i in xs:
          for k in range(9):
            if i != k:
              pos.append(add((6, {0: 1}), (-5, var(k, 0, i + 1))))
        for i in xs:
          for h in xs:
            if i < h:
              pos.append(add((3, total(i + 1, h + 1)), (-4, {0: 1})))
      if name.endswith('_z'):
        options = _module.modules['envelope'].options
        envelope = options(keys, branches[0][1], parents)
        for i in moment_base.ENVELOPE:
          _check(type(i) is int and 0 <= i < len(envelope))
          pos.append(envelope[i])
      if name.endswith('_c'):
        for i in xs:
          for k in range(9):
            if i != k:
              pos.append(add((6, {0: 1}), (-5, var(k, 0, i + 1))))
        for i in xs:
          for h in xs:
            if i < h:
              pos.append(add((3, total(i + 1, h + 1)), (-4, {0: 1})))
    for h in identities:
      eq.extend((_module.dot(h, {t: 1}) for t in range(_module.nt)))
    for i, j in [(0, 0), *ijs]:
      for a in range(9):
        T = {}
        for k in range(9):
          Z = var(k, i, j)
          T.update(_module.dot(Z, {_module.pairs[tuple(sorted((a, k)))]: 1}))
        for s in (i, j):
          if s:
            u = _module.pairs[tuple(sorted((a, s - 1)))]
            T[u] = T.get(u, 0) + 1
        eq.append(T)
    if _variant == 7:
      add_rows(keys, name, eq, pos)
    def new(r):
      q = _module.cleaner(r)
      if q:
        R.append(q)
    for h in pos:
      for F in fs:
        new(_module.dot(h, F))
      for a in range(9):
        new(_module.dot(h, {_module.pairs[a, a]: 1}))
    if _variant in (8, 10):
      ray_range_rows = _module.modules['ranges'].ray_range_rows
      for r in ray_range_rows(keys, branches[0][-1], edges):
        new(r)
    if _variant in (0, 1, 4, 7, 8, 9, 10):
      mixed_ray_rows = _module.modules['mixed_rays'].mixed_ray_rows
      probes = _module.modules['moment_base'].probes
      for r in mixed_ray_rows(keys, probes(branches[0][-1]), xs):
        new(r)
    if _variant == 1:
      if name.endswith(('_cap', '_id', '_en', '_range', '_box', '_n1', '_n2')):
        cross_ray_rows = _module.modules['cap'].cross_ray_rows
        for r in cross_ray_rows(keys, xs, probes(branches[0][-1])):
          new(r)
    ray_rows = _module.modules['rules'].ray_rows
    for r in ray_rows(keys, branches[0][-1]):
      new(r)
    if _variant == 0:
      apex_rows = _module.modules['rules'].apex_rows
      for r in apex_rows(keys, branches[0][-1]):
        new(r)
    if _variant in (2, 3, 5, 6):
      if name.startswith(('a', 'm')):
        adjacencies = _module.modules['moment_base'].adjacencies
        probes = _module.modules['moment_base'].probes
        ray_range_rows = _module.modules['ranges'].ray_range_rows
        for r in ray_range_rows(keys, branches[0][-1], adjacencies()):
          new(r)
      if name.startswith('m'):
        mixed_ray_rows = _module.modules['mixed_rays'].mixed_ray_rows
        for r in mixed_ray_rows(keys, probes(branches[0][-1]), xs):
          new(r)
    if _variant == 2:
      PRODUCTS = _module.modules['moment_base'].PRODUCTS
      if PRODUCTS:
        prod_rows = _module.modules['product_rows'].rows
        for r in prod_rows(keys, xs, fs, PRODUCTS):
          new(r)
      SIGNEDWALL = _module.modules['moment_base'].SIGNEDWALL
      if SIGNEDWALL:
        signed_rows = _module.modules['signed_wall_rows'].rows
        for r in signed_rows(keys, SIGNEDWALL, xs):
          new(r)
    if _variant in (2, 3, 6):
      PAIR = _module.modules['moment_base'].PAIR
    if _variant in (2, 6):
      BOTH = _module.modules['moment_base'].BOTH
      if BOTH:
        if _variant == 2:
          ends_rows = _module.modules['both_ends'].rows
        if _variant == 6:
          raise ArithmeticError('unexpected external factory')
        probes = _module.modules['moment_base'].probes
        for r in ends_rows(keys, probes(branches[0][-1]), xs):
          new(r)
    if _variant in (2, 3, 6):
      if PAIR:
        pair_rows = _module.modules['pair_rays'].rows
        probes = _module.modules['moment_base'].probes
        for r in pair_rows(keys, probes(branches[0][-1]), xs):
          new(r)
    if _variant in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10):
      if name.startswith(('a', 'm', 'w')):
        apex_rows = _module.modules['rules'].apex_rows
        for r in apex_rows(keys, branches[0][-1]):
          new(r)
    if _variant == 4:
      if name.endswith(('_x', '_y', '_z')):
        ray_range_rows = _module.modules['ranges'].ray_range_rows
        for r in ray_range_rows(keys, branches[0][1], edges):
          new(r)
      make = _module.modules['adaptive_rows'].make
      for spec in moment_base.TANGENTS:
        new(make(keys, branches[0][1], spec))
    return (keys, eq, R, pos)

  def ix_5(_module, i, j):
    return _module.pairs.index((min(i, j), max(i, j)))

  def sum_forms_6(_module, *summands):
    out = {}
    for c, row in summands:
      for k, v in row.items():
        out[k] = out.get(k, 0) + c * v
    return {k: v for k, v in out.items() if v}

  def vector_7(_module, i):
    return {i: 1}

  def dot_8(_module, u, v):
    f = {}
    for i, a in u.items():
      for j, b in v.items():
        q = _module.ix(i, j)
        f[q] = f.get(q, 0) + a * b
    return f

  def normal_9(_module, form):
    d = _module.reduce(_module.gcd, (abs(v) for v in form.values()), 0) or 1
    return tuple(sorted(((k, v // d) for k, v in form.items() if v)))

  def variant_gram_rows_20(_variant, _module, tree, j, other=()):
    v = list(map(_module.vector, range(_module.N)))
    x00 = _module.dot(v[0], v[0])
    depth = [0]
    for p in tree:
      depth.append(depth[p] + 1)
    fs = [_module.sum_forms((-1, x00), (-3, _module.dot(v[0], v[j])))]
    for i, c, k in other:
      _check(type(i) is int and type(k) is int and (0 <= i < _module.N) and (0 <= k < _module.N))
      _check(len(c) == _module.N and all((type(x) is int for x in c)) and any(c))
      direction = {t: x for t, x in enumerate(c)}
      fs.append(_module.sum_forms((-1, _module.dot(direction, v[i])), (-3, _module.dot(direction, v[k]))))
    for i, p in enumerate(tree, 1):
      xi = _module.dot(v[i], v[i])
      fs.extend((_module.sum_forms((1, _module.dot(v[i], v[p])), (-1, xi)), _module.sum_forms((1, x00), (-1, xi)), xi))
      for k, dk in enumerate(depth):
        if dk < depth[i] - 1:
          fs.append(_module.sum_forms((1, xi), (-1, _module.dot(v[i], v[k]))))
        if dk == depth[i] - 1 and k != p:
          fs.append(_module.sum_forms((1, _module.dot(v[i], v[p])), (-1, _module.dot(v[i], v[k]))))
    if _variant == 1:
      bounds = [(0, 1), (1, 8), (1, 4), (347, 1000), (27, 64), (49, 100), (54, 100), (58, 100)]
      for i in range(1, _module.N):
        q = i
        for a, b in bounds:
          q = tree[q - 1]
          fs.append(_module.sum_forms((a, _module.dot(v[q], v[q])), (b, _module.dot(v[q], v[i]))))
          if not q:
            break
    return set(map(_module.normal, fs))

  def forced_11(_module, i):
    tr = _module.TREES[_module.TREE]
    paths = [[0]]
    for k, p in enumerate(tr, 1):
      paths.append([*paths[p], k])
    return all((len(q) < len(paths[i]) or i in q for q in paths))

  def forced_47(_module, i):
    ds, edges = _module.topology()
    return all((ds[k] < ds[i] or k in edges[i] for k in range(_module.N)))

  def adjacencies_12(_module):
    tr = _module.TREES[_module.TREE]
    paths = [[0]]
    for i, p in enumerate(tr, 1):
      paths.append([*paths[p], i])
    pairs = []
    for i in range(1, _module.N):
      candidates = [k for k, path in enumerate(paths) if i not in path and len(path) >= len(paths[i]) - 1]
      if len(candidates) == 1:
        p = candidates[0]
        _check(p == tr[i - 1])
        pairs.extend(((i, p), (p, i)))
    return pairs

  def adjacencies_48(_module):
    tr = _module.TREES[_module.TREE]
    ds, edges = _module.topology()
    pairs = []
    for i in range(1, _module.N):
      possible = [k for k in range(_module.N) if k not in edges[i] and ds[k] >= ds[i] - 1]
      if len(possible) == 1:
        p = possible[0]
        _check(p == tr[i - 1])
        pairs.extend(((i, p), (p, i)))
    return pairs

  def configure_13(_module, name):
    _check(name == 'm012')
    return []

  def probes_14(_module, j):
    return [(_module.vector(0), 0), ({0: -1}, j), *((_module.vector(i), _module.TREES[_module.TREE][i - 1]) for i in range(1, 9) if _module.forced(i)), *[({t: -v for t, v in enumerate(c) if v}, k) for _, c, k in _module.extra]]

  def probes_29(_module, j):
    out = _module.historical_probes(j)
    if _module.NORM_SIDE:
      _check(_module.TREE == 278 and _module.NORM_SIDE in (1, 2))
      out.append((_module.vector(_module.NORM_SIDE), 0))
    return out

  def probes_49(_module, j):
    extra = []
    return [*extra, (_module.vector(0), 0), ({0: -1}, j), *((_module.vector(i), _module.TREES[_module.TREE][i - 1]) for i in range(1, 9) if _module.forced(i)), *[(dict(((i, -v) for i, v in enumerate(c) if v)), k) for _, c, k in _module.EXTRA]]

  def probes_66(_module, j):
    return [(_module.vector(0), 0), ({0: -1}, j), *((_module.vector(i), _module.TREES[_module.TREE][i - 1]) for i in range(1, 9) if _module.forced(i)), *[(dict(((i, -v) for i, v in enumerate(c) if v)), k) for _, c, k in _module.EXTRA]]

  def probes_83(_module, j):
    return [(_module.vector(0), 0), ({0: -1}, j), *((_module.vector(i), _module.TREES[_module.TREE][i - 1]) for i in range(1, 9) if _module.forced(i))]

  def variant_rows_42(_variant, _module, tree, branches, ordered=False, minimize=False):
    if _variant in (1, 2, 3):
      branches = [*branches, *_module.EXTRA]
    j = branches[0][-1]
    forms = _module.gram_rows(tree, j, branches[1:])
    if _variant == 2:
      for row in _module.GPHASE:
        _check(row and all((0 <= a <= b < 9 and type(w) is int for (a, b, w) in row)))
        forms.add(_module.normal({_module.ix(a, b): w for a, b, w in row}))
      forms.update((_module.normal(_module.sum_forms((1, _module.dot(_module.vector(a), _module.vector(a))), (-1, _module.dot(_module.vector(b), _module.vector(b))))) for a, b in _module.ORDER))
    e = list(map(_module.vector, range(_module.N)))
    if _variant == 3:
      for source, w, triple in _module.CAPPED:
        _check(type(source) is int and 0 <= source < _module.N and (len(w) == _module.N) and all((type(v) is int for v in w)))
        _check(len(triple) == len(set(triple)) == 3 and all((type(k) is int and 0 <= k < _module.N and (k != source) for k in triple)))
        a, b, c = triple
        ray = {i: x for i, x in enumerate(w) if x}
        forms.add(_module.normal(_module.dot(ray, _module.sum_forms((-5, e[source]), (-6, e[a]), (-6, e[b]), (-3, e[c])))))
        forms.update((_module.normal(_module.dot(ray, _module.sum_forms((1, e[c]), (-1, e[k])))) for k in (a, b)))
        forms.update((_module.normal(_module.dot(ray, _module.sum_forms((1, e[k]), (-1, e[c])))) for k in range(_module.N) if k != source and k not in triple))
    for br in branches:
      if len(br) == 2:
        i, j = br
        c = e[0]
      else:
        i, w, j = br
        c = {k: x for k, x in enumerate(w)}
      if minimize:
        forms.update((_module.normal(_module.dot(c, _module.sum_forms((1, e[k]), (-1, e[j])))) for k in range(_module.N) if k != j))
      elif ordered:
        forms.update((_module.normal(_module.dot(c, _module.sum_forms((1, e[i]), (3, e[k])))) for k in range(j)))
    return [dict(x) for x in sorted(forms)]

  def ray_rows_16(_module, labels, j, caps=True):
    K = {tuple(k): t for t, k in enumerate(labels)}

    def v(k, a, b):
      return {K[k, a, b]: 1} if (k, a, b) in K else {}

    def product(c, r):
      return {45 * k + t: x * y for k, x in c.items() for t, y in r.items()}
    out = []
    root = _module.vector(0)
    probes = [(root, 0), ({0: -1}, j)]
    supported = _module.modules['moment_base'].probes
    probes = supported(j)
    for ray, p in probes:
      d = _module.dot(ray, _module.vector(p))
      for h in range(9):
        if p == h or (p, 0, h + 1) not in K:
          continue
        m = v(p, 0, 0)
        s = v(p, 0, h + 1)
        q = v(p, h + 1, h + 1)
        e = _module.dot(ray, _module.vector(h))
        for comp in (False, True):
          point = _module.add((3, d), (1, e)) if comp else _module.add((1, d), (-1, e))
          first = _module.add((4, m), (-1, s)) if comp else s
          second = _module.add((16, m), (-8, s), (1, q)) if comp else q
          out.append(_module.add((3, product(first, d)), (-1, product(m, point))))
          if q:
            out.extend([_module.add((6, product(first, d)), (1, product(first, point)), (-2, product(m, point)), (-2, product(second, d))), _module.add((2, product(second, d)), (-1, product(first, point)))])
            for u in range(5):
              for t in range(5):
                out.append(_module.add((8, product(second, d)), (2, product(first, point)), (-2 * u, product(m, point)), (-18 * t, product(first, d)), (u * u + 9 * t * t, product(m, d))))
    if any(((k, 1, 1) in K for k in range(9))):
      row = _module.add(*[(1, product(v(k, 1, 1), {_module.ix(0, 0): 1})) for k in range(9)], (-12, {_module.ix(0, 0): 1}), (-18, {_module.ix(0, j): 1}))
      out.append(row)
    return out

  def apex_rows_17(_module, labels, j):
    K = {tuple(k): t for t, k in enumerate(labels)}
    rows = []
    probes = _module.modules['moment_base'].probes
    for ray, p in probes(j):
      d = _module.dot(ray, _module.vector(p))
      for h in range(9):
        z = {K[k, h + 1, h + 1]: 1 for k in range(9) if (k, h + 1, h + 1) in K}
        if not z:
          continue
        e = _module.dot(ray, _module.vector(h))
        td = {45 * k + i: v for k in z for i, v in d.items()}
        for t in range(-6, 3):
          rows.append(_module.add((12, td), (t * t - 36, d), (-4 * t, e)))
    return rows

  def mixed_ray_rows_18(_module, keys, probes, selected):
    lookup = {tuple(k): i for i, k in enumerate(keys)}

    def prod(h, form):
      return {45 * k + i: a * b for k, a in h.items() for i, b in form.items()}

    def var(p, i, j):
      if p + 1 in (i, j):
        return {}
      return {lookup[p, min(i, j), max(i, j)]: 1}
    out = []
    for i, j in _module.combinations(selected, 2):
      for sign in (-1, 1):
        coeff = {i: 1, j: sign}
        c = 1 + sign

        def q(p):
          return _module.add(*[(wx * wy, var(p, x + 1, y + 1)) for x, wx in coeff.items() for y, wy in coeff.items()])
        total = _module.add(*[(1, q(p)) for p in range(9)])
        for ray, p in probes:
          D = _module.dot(ray, _module.vector(p))
          e = _module.dot(ray, coeff)
          point = _module.add((c, D), (-1, e))
          H = var(p, 0, 0)
          S = _module.add(*[(w, var(p, 0, x + 1)) for x, w in coeff.items()])
          TD = prod(q(p), D)
          SD = prod(S, D)
          HD = prod(H, D)
          SP = prod(S, point)
          HP = prod(H, point)
          mrange = range(-4, 5) if sign < 0 else range(9)
          for u in mrange:
            for z in mrange:
              out.append(_module.add((8, TD), (2, SP), (-2 * u, HP), (-18 * z, SD), (u * u + 9 * z * z, HD)))
          for z in range(-9, 10) if sign < 0 else range(-12, 5):
            out.append(_module.add((12, prod(total, D)), (z * z - 36 * c * c, D), (-4 * z, e)))
    return out

  def scalar_rows_19(_module, keys, edges):
    K = {tuple(k): i for i, k in enumerate(keys)}
    out = []

    def var(*k):
      return {K[k]: 1}
    for p, j in edges:
      if (p, j + 1, j + 1) not in K:
        continue
      h = var(p, 0, 0)
      s = var(p, 0, j + 1)
      t = var(p, j + 1, j + 1)
      out.extend([_module.add((8, h), (-3, s)), _module.add((3, s), (-1, t))])
      for z in range(1, 9):
        out.append(_module.add((8, t), (-6 * z, s), (z * z, h)))
    return out

  def variant_ray_range_rows_52(_variant, _module, keys, j, edges):
    K = {tuple(k): i for i, k in enumerate(keys)}
    if _variant == 0:
      probes = [(_module.vector(0), 0), ({0: -1}, j)] + [(_module.vector(i), i - 1) for i in range(1, 9)]
    if _variant == 1:
      supported = _module.modules['moment_base'].probes
      probes = supported(j)
    if _variant == 2:
      support = _module.modules['moment_base'].probes
      probes = support(j)
    out = []
    def product(k, r):
      return {45 * K[k] + a: b for a, b in r.items()}
    for ray, p in probes:
      D = _module.dot(ray, _module.vector(p))
      for k, l in edges:
        if k != p or (p, l + 1, l + 1) not in K:
          continue
        d = _module.add((1, D), (-1, _module.dot(ray, _module.vector(l))))
        T = product((p, l + 1, l + 1), D)
        S = product((p, 0, l + 1), D)
        H = product((p, 0, 0), D)
        point = product((p, 0, 0), d)
        for a in range(7):
          for b in range(1, 9):
            out.append(_module.add((96, T), (24 * b - 108 * a, S), (-16 * b, point), (27 * a * a + 4 * b * b, H)))
    return out

  def variant_load_54(_variant, _module, tree, j):
    _module.mb.TREE = tree
    if _variant == 0:
      data = interval_tables[tree, j]
    if _variant == 1:
      raise ArithmeticError('unexpected external range source')
    _module.check(tree, j, data)
    out = {}
    for ir, cs, lower, n, d, _ in data:
      key = (ir, tuple(cs))
      lo, hi = out.get(key, (4 * sum((x for x in cs if x < 0)), 4 * sum((x for x in cs if x > 0))))
      if lower:
        lo = max(lo, _module.F(n, d))
      else:
        hi = min(hi, _module.F(n, d))
      _check(lo <= hi)
      out[key] = (lo, hi)
    return out

  def normalize_23(_module, r):
    if not r:
      return {}
    den = _module.lcm(*(_module.F(v).denominator for v in r.values()))
    v = {i: int(a * den) for i, a in r.items()}
    g = _module.gcd(*v.values())
    return {i: a // g for i, a in v.items() if a}

  def options_24(_module, keys, tree, j):
    lookup = {k: t for t, k in enumerate(keys)}
    labels = {i for i in range(9) if any(((k, 0, i + 1) in lookup for k in range(9)))}

    def var(k, i, h):
      ii, jj = sorted((i, h))
      if k + 1 in (ii, jj):
        return {}
      return {lookup[k, ii, jj]: 1}
    add = _module.mb.sum_forms
    for (ir, cs), (lo, hi) in _module.load(tree, j).items():
      if not {i for i, c in enumerate(cs) if c} <= labels:
        continue
      ray, k = _module.mb.probes(j)[ir]
      H = var(k, 0, 0)
      pairs = [(i + 1, c) for i, c in enumerate(cs) if c]
      offset = sum(cs)
      S = add(*[(v, var(k, 0, i)) for i, v in pairs])

      def second(k):
        return add(*[(a * b, var(k, i, h)) for i, a in pairs for h, b in pairs])
      T = second(k)
      dist = max(lo - offset, offset - hi, 0)
      if dist:
        V = add(*[(1, second(z)) for z in range(9)])
        yield _module.normalize(add((3, V), (-9 * offset ** 2 - dist ** 2, {0: 1})))
      low = 4 * sum((c for c in cs if c < 0))
      high = 4 * sum((c for c in cs if c > 0))
      yield _module.normalize(add((3, S), (-2 * low - lo, H)))
      yield _module.normalize(add((-3, S), (2 * high + hi, H)))
      for t in range(2 * low, 2 * high + 1):
        q = _module.F(t, 2)
        r = min(max(q, lo), hi)
        if q == r:
          continue
        yield _module.normalize(add((8, T), (2 * r - 18 * q, S), (9 * q * q - r * r, H)))

  def historical_probes_25(_module, j):
    return [(_module.vector(0), 0), ({0: -1}, j), *((_module.vector(i), _module.TREES[_module.TREE][i - 1]) for i in range(1, 9) if _module.forced(i)), *[(dict(((i, -v) for i, v in enumerate(c) if v)), k) for _, c, k in _module.EXTRA]]

  def variant_proven_adjacencies_62(_variant, _module):
    tr = _module.TREES[_module.TREE]
    paths = [(0,)]
    for i, p in enumerate(tr, 1):
      paths.append((*paths[p], i))
    edges = []
    for i, p in enumerate(tr, 1):
      if all((j == p or i in path or len(path) < len(paths[i]) - 1 for j, path in enumerate(paths))):
        edges.extend([(i, p), (p, i)])
    if _variant == 0:
      if _module.NORM_SIDE:
        _check(_module.TREE == 278 and _module.NORM_SIDE in (1, 2))
        edges.extend([(0, _module.NORM_SIDE), (_module.NORM_SIDE, 0)])
    return edges

  def ancestor_forms_28(_module, tree):
    bounds = ((0, 1), (1, 8), (1, 4), (347, 1000), (27, 64), (49, 100), (54, 100), (58, 100))
    result = []
    for i in range(1, 9):
      p = i
      for num, den in bounds:
        p = tree[p - 1]
        result.append(_module.sum_forms((num, _module.dot(_module.vector(p), _module.vector(p))), (den, _module.dot(_module.vector(p), _module.vector(i)))))
        if p == 0:
          break
    return result

  def sides_30(_module, tree, j, ray, facet, coeff):
    normal = _module.mb.dot(ray, _module.mb.vector(facet))
    offset = sum(coeff)
    direction = _module.mb.dot(ray, {i: c for i, c in enumerate(coeff) if c})
    value = _module.mb.sum_forms((offset, normal), (-1, direction))
    return (normal, value)

  def forms_31(_module, tree, j):
    _check(tree in (254, 278) and j in range(9))
    _module.mb.TREE = tree
    return _module.mb.rows(_module.mb.TREES[tree], [[0, j]], ordered=True, minimize=True) + _module.mb.ancestor_forms(_module.mb.TREES[tree])

  def matrix_32(_module, row):
    return [[(2 if i == j else 1) * row.get(_module.mb.ix(i, j), 0) for j in range(9)] for i in range(9)]

  def form_for_33(_module, D, value, lower, num, den):
    sign = 1 if lower else -1
    return _module.mb.sum_forms((sign * num, D), (-sign * den, value))

  def check_34(_module, tree, j, records):
    definite = _module.modules['check'].definite
    allowed = _module.mb.probes(j)
    base = _module.forms(tree, j)
    mats = [_module.matrix(r) for r in base]
    for ir, cs, lower, num, den, w in records:
      _check(type(ir) is int and 0 <= ir < len(allowed))
      _check(type(lower) is bool and len(cs) == 9 and all((type(x) is int for x in cs)))
      _check(type(num) is int and type(den) is int and (den > 0))
      ray, p = allowed[ir]
      D, v = _module.sides(tree, j, ray, p, cs)
      M = [*mats, _module.matrix(_module.form_for(D, v, lower, num, den))]
      _check(len(w) == len(M) and all((type(x) is int and x >= 0 for x in w)))
      tot = [[-sum((z * m[a][b] for z, m in zip(w, M))) for b in range(9)] for a in range(9)]
      _check(definite(tot))
    return len(records)

  def definite_35(_module, a):
    last = 1
    n = len(a)
    for k in range(n):
      p = a[k][k]
      if p <= 0:
        return False
      for i in range(k + 1, n):
        for j in range(i, n):
          v, r = divmod(p * a[i][j] - a[i][k] * a[k][j], last)
          _check(r == 0)
          a[i][j] = a[j][i] = v
      last = p
    return True

  def options_36(_module, keys, slacks):
    K = {key: v for v, key in enumerate(keys)}
    X = {0: 1}

    def block(k, i, j):
      a, b = sorted((i, j))
      return {K[k, a, b]: 1} if (k, a, b) in K else {}

    def tot(i, j):
      return _module.add(*[(1, block(k, i, j)) for k in range(9)])

    def clean(h):
      if not h:
        return {}
      den = _module.lcm(*(_module.F(c).denominator for c in h.values()))
      r = {i: int(den * c) for i, c in h.items()}
      g = _module.gcd(*r.values())
      return {i: c // g for i, c in r.items()}
    for i, j in _module.combinations_with_replacement(slacks, 2):
      M = tot(i + 1, j + 1)
      yield clean(_module.add((4, M), (-1, tot(i + 1, i + 1)), (-1, tot(j + 1, j + 1)), (4, X)))
      for k in range(9):
        H = block(k, 0, 0)
        si = block(k, 0, i + 1)
        sj = block(k, 0, j + 1)
        T = block(k, i + 1, j + 1)
        if i == j:
          yield clean(_module.add((10, X), (-9, si)))
          for a in (1, 2, 3, 4, 5, 6, 7):
            t = _module.F(a, 8)
            yield clean(_module.add((12, X), (-(10 + 2 * t) * (1 - t), si), (-(10 + 2 * t) * 4 * t / 3, H)))
        for fi, fj in _module.product((False, True), repeat=2):
          a, b = (4, -1) if fi else (0, 1)
          c, d = (4, -1) if fj else (0, 1)
          L = _module.add((a * c, H), (b * c, si), (a * d, sj), (b * d, T))
          yield clean(_module.add((15 * (a * c + a * d + b * c) + 6 * b * d, X), (3 * b * d, M), (-8, L)))
          sf = _module.add((a, H), (b, si))
          sg = _module.add((c, H), (d, sj))
          bf = _module.F(10, 9) * (a + b)
          bg = _module.F(10, 9) * (c + d)
          yield clean(_module.add((_module.F(9, 4), L), (-2 * bf, sg), (-2 * bg, sf), (2 * bf * bg, X)))
          U = _module.F(15, 8) * ((a + b) * (c + d) + _module.F(3, 5))
          yield clean(_module.add((_module.F(3, 2) * bf, sg), (-_module.F(3, 4), L), (-U, H), (_module.F(3, 4) * U, X)))
          yield clean(_module.add((_module.F(3, 2) * bg, sf), (-_module.F(3, 4), L), (-U, H), (_module.F(3, 4) * U, X)))

  def cut_37(_module, keys, i, J, K):
    _check(type(i) is int and 0 <= i < 9)
    _check(len(set(J)) == len(J) and len(set(K)) == len(K))
    _check(all((type(k) is int and 0 <= k < 9 for k in [*J, *K])))
    table = {key: k for k, key in enumerate(keys)}
    h = {}
    N = 9

    def term(key, coefficient):
      if not coefficient:
        return
      if key not in table:
        _check(key[0] + 1 == key[2])
        return
      index = table[key]
      h[index] = h.get(index, 0) + coefficient
    for j in J:
      term((j, 0, 0), -100)
      term((j, 0, i + 1), 25)
    for k in range(N):
      if k == i:
        continue
      U = min(15, 6 * (len(J) - (k in J)))
      L = max(0, 15 - 6 * (N - len(J) - (k not in J)))
      if k not in K:
        term((k, 0, i + 1), 5 * U)
      else:
        term((k, 0, i + 1), 5 * L)
        term(('X',), -6 * L)
        for j in J:
          term((j, 0, k + 1), 30)
    return {k: v for k, v in h.items() if v}

  def more_38(_module, keys, slacks, specs):
    add = _module.modules['moment_base'].sum_forms
    K = {key: t for t, key in enumerate(keys)}
    forms = [_module.cut(keys, *spec) for spec in specs]
    for t, (k, i, j) in enumerate(keys[1:], 1):
      if not (i and j):
        continue
      total = {v: 1 for key, v in K.items() if len(key) == 3 and key[1:] == (i, j)}
      forms.append(add((6, {0: 1}), (3, total), (-8, {t: 1})))
    return forms

  def scalar_caps_39(_module, keys, slacks):
    sum_forms = _module.modules['moment_base'].sum_forms
    K = {key: index for index, key in enumerate(keys)}
    base = {0: 1}
    out = []

    def block(key):
      return {K[key]: 1} if key in K else {}
    for i in slacks:
      for k in range(9):
        if i != k:
          out.append(sum_forms((6, base), (-5, block((k, 0, i + 1)))))
    for i in slacks:
      for j in slacks:
        if i >= j:
          continue
        total = sum_forms(*[(1, block((k, i + 1, j + 1))) for k in range(9)])
        out.append(sum_forms((3, total), (-4, base)))
    return out

  def cross_ray_rows_40(_module, keys, slacks, rays):
    """Triangle moments give 4 E(fg) >= f(v) E(g) + g(v) E(f)."""
    from itertools import combinations, product
    add = _module.modules['moment_base'].sum_forms
    dot = _module.modules['moment_base'].dot
    vector = _module.modules['moment_base'].vector
    K = {key: index for index, key in enumerate(keys)}

    def block(key):
      return {K[key]: 1} if key in K else {}

    def lift(h, F):
      return {45 * k + i: v * w for k, v in h.items() for i, w in F.items()}
    out = []
    for ray, k in rays:
      D = dot(ray, vector(k))
      H = block((k, 0, 0))
      for i, j in combinations(slacks, 2):
        si = block((k, 0, i + 1))
        sj = block((k, 0, j + 1))
        mix = block((k, i + 1, j + 1))
        for ci, cj in product((False, True), repeat=2):
          a, b = (4, -1) if ci else (0, 1)
          c, d = (4, -1) if cj else (0, 1)
          f = add((a, H), (b, si))
          g = add((c, H), (d, sj))
          df = add((a + b, D), (-b, dot(ray, vector(i))))
          dg = add((c + d, D), (-d, dot(ray, vector(j))))
          fg = add((a * c, H), (b * c, si), (a * d, sj), (b * d, mix))
          out.append(add((4, lift(fg, D)), (-1, lift(f, dg)), (-1, lift(g, df))))
    return out

  def residual_upper20_41(_module, coefficients, keys):
    """Twenty times a rigorous bound on the residual pairing with physical moments."""
    upper = 20 * coefficients[0]
    for t, c in enumerate(coefficients[1:], 1):
      key = keys[t // 45]
      if len(key) == 1:
        bound = 20
      elif key[1:] == (0, 0):
        bound = 15
      elif key[1] == 0:
        bound = 24
      else:
        bound = 96
      upper += bound * abs(c)
    return upper

  def rows_42(_module, keys, specs, slacks):
    ids = {tuple(x): k for k, x in enumerate(keys)}
    tri = list(_module.combinations_with_replacement(range(9), 2))
    which = {ij: t for t, ij in enumerate(tri)}
    ls = [0] + [i + 1 for i in slacks]
    for face, direction in specs:
      _check(0 <= face < 9 and len(direction) == len(ls) * 9 and all((type(v) is int for v in direction)))
      bypair = {}
      for h, v in enumerate(direction):
        for l, w in enumerate(direction[h:], h):
          a, b = sorted((ls[h // 9], ls[l // 9]))
          t = which[tuple(sorted((h % 9, l % 9)))]
          z = (a, b, t)
          bypair[z] = bypair.get(z, 0) + (1 if h == l else 2) * v * w
      out = {}

      def add(k, t, v):
        index = 45 * k + t
        out[index] = out.get(index, 0) + v
      for (i, j, t), val in bypair.items():
        add(0, t, 42 * val)
        for k in range(9):
          key = ids.get((k, i, j))
          if key is not None:
            add(key, t, (21 if k != face else -29) * val)
      yield out

  def blocks_43(_module, keys, face, slacks):
    ids = {tuple(x): k for k, x in enumerate(keys)}
    labels = [0] + [i + 1 for i in slacks]

    def one(a, b):
      i, j = sorted((a, b))
      coeff = {0: 42}
      for k in range(9):
        key = ids.get((k, i, j))
        if key is not None:
          coeff[key] = 21 if k != face else -29
      return coeff
    return [[one(a, b) for b in labels] for a in labels]

  def rows_45(_module, keys, probes, slacks):
    ids = {tuple(key): i for i, key in enumerate(keys)}
    for ray, face in probes:
      d = _module.dot(ray, _module.vector(face))
      for i in slacks:
        e = _module.dot(ray, _module.vector(i))
        total = {45 * ids[k, i + 1, i + 1] + q: v for k in range(9) if k != i for q, v in d.items()}
        for n in range(1, 10):
          yield _module.add((24, total), (n * n - 81, d), (6 * n - 6, e))

  def topology_46(_module):
    tr = _module.TREES[_module.TREE]
    ds = [0]
    edges = {i: {i} for i in range(_module.N)}
    for i, p in enumerate(tr, 1):
      ds.append(ds[p] + 1)
      edges[p].add(i)
    for u, v in _module.ORDER:
      _check(type(u) is int and type(v) is int and (0 <= u < _module.N) and (0 <= v < _module.N) and (u != v))
      edges[u].add(v)
    for h in range(_module.N):
      for i in range(_module.N):
        if h in edges[i]:
          edges[i] |= edges[h]
    return (ds, edges)

  def variant_scalar_98(_variant, _module, keys, spec):
    face, slack, a, b, mixed = spec
    _check(all((type(v) is int for v in (face, slack, a, b, mixed))))
    if _variant == 0:
      _check(0 <= face < 9 and 0 <= slack < 9 and (b > 0) and (mixed in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13)))
    if _variant == 1:
      _check(0 <= face < 9 and 0 <= slack < 9 and (b > 0) and (mixed in (0, 1, 2, 3)))
    if _variant == 2:
      _check(0 <= face < 9 and 0 <= slack < 9 and (b > 0) and (mixed in (0, 1)))
    if _variant == 3:
      _check(0 <= face < 9 and 0 <= slack < 9 and (b > 0) and (mixed in (0, 1, 2, 3, 4, 5, 6, 7)))
    t = _module.F(a, b)
    if _variant == 0:
      _check(mixed in (5, 6, 7, 8, 10, 11, 12) or _module.F(-1, 3) <= t <= 1)
    if _variant in (1, 2):
      _check(_module.F(-1, 3) <= t <= 1)
    if _variant == 3:
      _check(mixed in (5, 6, 7) or _module.F(-1, 3) <= t <= 1)
    K = {tuple(key): i for i, key in enumerate(keys)}
    h = {}
    def add(key, value):
      r = K.get(key)
      if r is None:
        _check(key[0] + 1 in key[1:])
        return
      h[r] = h.get(r, 0) + value
    if _variant == 0:
      if mixed == 13:
        _check(a == b == 1 and face == slack)
        add(('X',), 78)
        add((face, 0, 0), -176)
        for k in range(9):
          add((k, slack + 1, slack + 1), 9)
        return {k: v for k, v in h.items() if v}
      if mixed == 10:
        _check(a == b == 1)
        add(('X',), 10)
        add((face, 0, slack + 1), -9)
        return {k: v for k, v in h.items() if v}
      if mixed == 11:
        _check(0 <= a < 9 and b in (1, 2, 3, 4))
        u = 1 if b in (1, 2) else -1
        v = 1 if b in (1, 3) else -1
        f0 = 0 if u == 1 else 4
        g0 = 0 if v == 1 else 4
        r, s = sorted((slack + 1, a + 1))
        add(('X',), 31 * (5 * f0 * g0 + 5 * f0 * v + 5 * g0 * u + 2 * u * v))
        for k in range(9):
          add((k, r, s), 31 * u * v)
        add((face, 0, 0), -100 * f0 * g0)
        add((face, 0, slack + 1), -100 * g0 * u)
        add((face, 0, a + 1), -100 * f0 * v)
        add((face, r, s), -100 * u * v)
        return {k: v for k, v in h.items() if v}
      if mixed == 12:
        _check(0 <= a < 9 and b in (1, 2, 3, 4))
        r, s = sorted((slack + 1, a + 1))
        cap = _module.F(10, 9)
        tc = _module.F(62, 25)
        if b in (1, 2):
          add(('X',), _module.F(3, 4) * tc)
          add((face, 0, 0), -tc)
          add((face, r, s), -_module.F(3, 4))
          add((face, 0, (slack if b == 1 else a) + 1), _module.F(3, 2) * cap)
        else:
          add(('X',), 2 * cap ** 2)
          add((face, 0, slack + 1), -2 * cap)
          add((face, 0, a + 1), -2 * cap)
          add((face, r, s), _module.F(9, 4)) if b == 3 else add((face, 0, 0), 3 * tc)
        den = _module.lcm(*(v.denominator for v in h.values()))
        coeff = {k: int(v * den) for k, v in h.items() if v}
        common = _module.reduce(_module.gcd, coeff.values(), 0)
        return {k: v // common for k, v in coeff.items()}
      if mixed == 9:
        _check(0 <= t <= 1)
        add(('X',), 12)
        add((face, 0, slack + 1), -(10 + 2 * t) * (1 - t))
        add((face, 0, 0), -(10 + 2 * t) * 4 * t / 3)
        den = _module.lcm(*(v.denominator for v in h.values()))
        coeff = {k: int(v * den) for k, v in h.items() if v}
        common = _module.reduce(_module.gcd, coeff.values(), 0)
        return {k: v // common for k, v in coeff.items()}
      if mixed == 8:
        _check(0 <= a < 9 and b in (1, 2, 3, 4))
        r, s = sorted((slack + 1, a + 1))
        if b in (1, 2):
          add(('X',), 45)
          add((face, 0, 0), -60)
          add((face, r, s), -15)
          add((face, 0, (slack if b == 1 else a) + 1), 36)
        else:
          add(('X',), 288)
          add((face, 0, slack + 1), -240)
          add((face, 0, a + 1), -240)
          add((face, r, s), 225) if b == 3 else add((face, 0, 0), 900)
        return {k: v for k, v in h.items() if v}
    if _variant in (0, 3):
      if mixed == 7:
        _check(b in (1, 2) and 0 <= a < 9)
        r, s = sorted((slack + 1, a + 1))
        u, v = sorted((face + 1, (slack if b == 1 else a) + 1))
        add(('X',), 82)
        for k in range(9):
          add((k, r, s), 5)
          add((k, u, v), -12)
        add((face, r, s), -32)
        return {k: v for k, v in h.items() if v}
      if mixed == 6:
        _check(b == 1 and 0 <= a < 9 * len(_module.GRID5) ** 2)
        ji = a % 9
        t = _module.GRID5[a // 9 % len(_module.GRID5)]
        u = _module.GRID5[a // 9 // len(_module.GRID5)]
        d = _module.F(2, 3) * (1 + max(min(-t / 3, 3 * t / 5), min(-u / 3, 3 * u / 5)))
        r, s = sorted((slack + 1, ji + 1))
        add(('X',), _module.F(5, 6) * (1 - _module.F(3, 5) * t * u))
        for k in range(9):
          add((k, r, s), t * u / 6)
        add((face, 0, 0), -d * (1 - t) * (1 - u))
        add((face, 0, slack + 1), -d * t * (1 - u))
        add((face, 0, ji + 1), -d * u * (1 - t))
        add((face, r, s), -d * t * u)
        den = _module.lcm(*(v.denominator for v in h.values()))
        coeff = {k: int(v * den) for k, v in h.items() if v}
        common = _module.reduce(_module.gcd, coeff.values(), 0)
        return {k: v // common for k, v in coeff.items()}
      if mixed == 5:
        _check(b == 1 and 0 <= a < 9)
        r, s = sorted((slack + 1, a + 1))
        add(('X',), 6)
        for k in range(9):
          add((k, r, s), 3)
        add((face, r, s), -8)
        return {k: v for k, v in h.items() if v}
      if mixed == 4:
        _check(t > 0)
        beta = _module.F(3, 10) / t
        c = 1 - t / 2 - beta / 15
        add(('X',), _module.F(4, 5) - _module.F(6, 5) * beta * (_module.F(3, 5) + _module.F(1, 15)))
        add((face, 0, slack + 1), -c)
        for k in range(9):
          add((k, slack + 1, slack + 1), _module.F(6, 25) * beta)
        den = _module.lcm(*(v.denominator for v in h.values()))
        coeff = {k: int(v * den) for k, v in h.items() if v}
        common = _module.reduce(_module.gcd, coeff.values(), 0)
        return {k: v // common for k, v in coeff.items()}
    if _variant in (0, 1, 3):
      if mixed in (1, 3):
        factor = 25 - 9 * t * t if mixed == 1 else 75 + 20 * t - 15 * t * t
        add(('X',), 20 + 12 * t if mixed == 1 else 60 + 52 * t)
        for k in range(9):
          r, s = sorted((face + 1, slack + 1))
          add((k, r, s), -4 * t if mixed == 1 else -12 * t)
      else:
        _check(t >= 0)
        factor = 5 - 3 * t if mixed == 0 else 15 - 5 * t
        add(('X',), 4 if mixed == 0 else 12)
    if _variant == 2:
      if mixed:
        factor = 25 - 9 * t * t
        add(('X',), 20 + 12 * t)
        for k in range(9):
          r, s = sorted((face + 1, slack + 1))
          add((k, r, s), -4 * t)
      else:
        _check(t >= 0)
        factor = 5 - 3 * t
        add(('X',), 4)
    add((face, 0, 0), -factor * (1 - t))
    add((face, 0, slack + 1), -factor * t)
    den = _module.lcm(*(v.denominator for v in h.values()))
    h = {k: int(v * den) for k, v in h.items() if v}
    common = _module.reduce(_module.gcd, h.values(), 0)
    return {k: v // common for k, v in h.items()}

  def variant_options_100(_variant, _module, keys):
    K = set(map(tuple, keys))
    slacks = [i for i in range(9) if any(((k, 0, i + 1) in K for k in range(9)))]
    for i in slacks:
      for k in range(9):
        if _variant in (0, 3):
          for j in slacks:
            if j >= i:
              yield [k, i, j, 1, 5]
              if _variant == 0:
                for u in (1, 2, 3, 4):
                  yield [k, i, j, u, 11]
                  yield [k, i, j, u, 12]
                for u in (1, 2, 3, 4):
                  yield [k, i, j, u, 8]
              if k in slacks:
                yield [k, i, j, 1, 7]
                if i != j:
                  yield [k, i, j, 2, 7]
              for it in range(len(_module.GRID5)):
                for iu in range(len(_module.GRID5)):
                  if i != j or it <= iu:
                    yield [k, i, j + 9 * (it + len(_module.GRID5) * iu), 1, 6]
        if _variant == 0:
          yield [k, i, 1, 1, 10]
          if k == i:
            yield [k, i, 1, 1, 13]
          for u in (_module.F(1, 4), _module.F(1, 2), _module.F(3, 4)):
            yield [k, i, u.numerator, u.denominator, 9]
        if _variant in (0, 3):
          for radius in (_module.F(1, 5), _module.F(1, 4), _module.F(1, 3), _module.F(2, 5), _module.F(1, 2)):
            yield [k, i, radius.numerator, radius.denominator, 4]
        if _variant in (0, 1, 3):
          for m in (0, 1, 2, 3):
            r, s = sorted((i + 1, k + 1))
            if m in (1, 3) and (not any(((z, r, s) in K for z in range(9)))):
              continue
            for t in {_module.F(n, d) for d in (2, 3, 5, 8, 12) for n in range(-d // 3, d + 1) if _module.F(n, d) >= _module.F(-1, 3) and (m in (1, 3) or n >= 0)}:
              yield [k, i, t.numerator, t.denominator, m]
        if _variant == 2:
          for m in (0, 1):
            r, s = sorted((i + 1, k + 1))
            if m and (not any(((z, r, s) in K for z in range(9)))):
              continue
            for t in {_module.F(n, d) for d in (2, 3, 5, 8, 12) for n in range(-d // 3, d + 1) if _module.F(n, d) >= _module.F(-1, 3) and (m or n >= 0)}:
              yield [k, i, t.numerator, t.denominator, m]

  def variant_preferred_102(_variant, _module, idx, j, name, previous):
    # Offline mode has no discretionary search cuts; restore exactly the embedded ones.
    return [list(row) for row in sorted({tuple(row) for row in previous})]

  def scalar_55(_module, keys, slacks, face, v, signed):
    labels = [0] + [i + 1 for i in slacks]
    _check(0 <= face < 9 and len(v) == len(labels) and all((type(c) is int for c in v)))
    _check(signed in (0, 1))
    ids = {tuple(x): k for k, x in enumerate(keys)}
    out = {0: 42 * sum(v) ** 2} if signed else {}
    for r, a in enumerate(labels):
      for s, b in enumerate(labels[r:], r):
        c = v[r] * v[s] * (1 if r == s else 2)
        i, j = sorted((a, b))
        for k in range(9) if signed else (face,):
          t = ids.get((k, i, j))
          if t is not None:
            out[t] = out.get(t, 0) + c * ((21 if k != face else -29) if signed else 1)
    return {t: c for t, c in out.items() if c}

  def rows_56(_module, keys, slacks, forms, specs):
    for signed, face, g, v in specs:
      _check(type(g) is int and 0 <= g < len(forms))
      h = _module.scalar(keys, slacks, face, v, signed)
      yield {45 * k + t: c * d for k, c in h.items() for t, d in forms[g].items()}

  def rows_57(_module, keys, probes, labels):
    K = {tuple(k): i for i, k in enumerate(keys)}

    def h(k, a, b):
      if k + 1 in (a, b):
        return {}
      return {K[k, min(a, b), max(a, b)]: 1}

    def P(h, g):
      return {45 * k + t: v * w for k, v in h.items() for t, w in g.items()}
    out = []
    for ray, k in probes:
      D = _module.dot(ray, _module.vector(k))
      H = h(k, 0, 0)
      for i, j in _module.combinations(labels, 2):
        if k in (i, j):
          continue
        S = h(k, 0, i + 1)
        U = h(k, 0, j + 1)
        T = h(k, i + 1, j + 1)
        e = _module.add((1, D), (-1, _module.dot(ray, _module.vector(i))))
        d = _module.add((1, D), (-1, _module.dot(ray, _module.vector(j))))
        for f in (0, 1):
          for g in (0, 1):
            Sf = _module.add((4 * f, H), (1 - 2 * f, S))
            Ug = _module.add((4 * g, H), (1 - 2 * g, U))
            E = _module.add((4 * f, D), (1 - 2 * f, e))
            V = _module.add((4 * g, D), (1 - 2 * g, d))
            mixed = _module.add((16 * f * g, H), (4 * g * (1 - 2 * f), S), (4 * f * (1 - 2 * g), U), ((1 - 2 * f) * (1 - 2 * g), T))
            out.append(_module.add((4, P(mixed, D)), (-1, P(Sf, V)), (-1, P(Ug, E))))
    return out

  def bounds_64(_module, par, j):
    paths = [[0]]
    for i, p in enumerate(par, 1):
      paths.append([*paths[p], i])
    e = len(paths[j]) - 1
    out = []
    for i, path in enumerate(paths):
      d = len(path) - 1
      if d == 0:
        out.append((_module.F(1), _module.F(1)))
        continue
      up = -_module.F(2)
      lo = _module.F(2)
      for tick in range(0, min(180, 90 * d) * 2):
        l, r = (_module.F(tick, 2), _module.F(tick + 1, 2))
        cmin, cmax = (_module.cosine(r)[0], _module.cosine(l)[1])
        nmax = max(_module.F(0), _module.cosine(l / d)[1]) ** d
        nmin = _module.F(0)
        if i in paths[j]:
          m = e - d + 1
          c = _module.cosine((180 - r) / m)[1]
          if c <= 0:
            continue
          nmin = 1 / (3 * c ** m)
          if nmin > nmax:
            continue
        lo = min(lo, cmin * (nmin if cmin >= 0 else nmax))
        up = max(up, cmax * (nmax if cmax >= 0 else nmin))
      _check(lo <= up)
      out.append((_module.F(_module.floor(lo * 10000), 10000), _module.F(_module.ceil(up * 10000), 10000)))
    L = out[j][0]
    out = [(max(a, L), b) for a, b in out]
    out[j] = (max(out[j][0], -_module.F(1)), min(out[j][1], -_module.F(1, 3)))
    if j != 8:
      for i in range(9):
        if len(paths[i]) > 1 and paths[i][-2] == j:
          out[i] = (out[i][0], min(out[i][1], (1 + out[j][1]) / 2))
    return out

  def options_65(_module, keys, j, parents):
    K = {tuple(key): i for i, key in enumerate(keys)}

    def var(k, i, h):
      return {K[k, i, h]: 1} if (k, i, h) in K else {}
    zz = _module.bounds(tuple(parents), j)
    forms = []
    for s, t in sorted({(i, h) for k, i, h in keys[1:]}):
      for sign, index in [(1, 1), (-1, 0)]:
        source = sum((zz[h - 1][index] for h in (s, t) if h))
        forms.append(_module.add((source * sign, {0: 1}), *[(sign * zz[k][index], var(k, s, t)) for k in range(9)]))
    for h in range(9):
      if not any(((i, h + 1, h + 1) in K for i in range(9))):
        continue
      for p in [0, j]:
        if p == h:
          continue
        H = var(p, 0, 0)
        S = var(p, 0, h + 1)
        T = var(p, h + 1, h + 1)
        if not p:
          dl, du = (1 - zz[h][1], 1 - zz[h][0])
        else:
          lo, hi = zz[h]
          corners = [1 + x / z for x in (lo, hi) for z in (-zz[j][0], -zz[j][1])]
          dl, du = (max(_module.F(0), min(corners)), min(_module.F(4), max(corners)))
        for m, q, L, U in [(S, T, dl, du), (_module.add((4, H), (-1, S)), _module.add((16, H), (-8, S), (1, T)), 4 - du, 4 - dl)]:
          forms.extend([_module.add((3, m), (-L, H)), _module.add((2, q), (-L, m))])
          l, r = (L / 3, (U + 8) / 3)
          forms.append(_module.add((4 + 2 * (l + r), m), (-3, q), (-2 * l * r, H)))
    clean = []
    for form in forms:
      if not form:
        continue
      den = _module.lcm(*(_module.F(x).denominator for x in form.values()))
      row = {i: int(v * den) for i, v in form.items() if v}
      g = _module.gcd(*row.values())
      clean.append({i: v // g for i, v in row.items()})
    return clean

  def cosine_69(_module, angle):
    """Rational enclosure of cos(angle) for degrees between 0 and 180."""
    if angle > 90:
      low, high = _module.cosine(180 - angle)
      return (-high, -low)
    if angle == 90:
      return (_module.F(0), _module.F(0))
    x = _module.F(angle) * 314159265 / (180 * 10 ** 8)
    s = sum(((-1) ** i * x ** (2 * i) / _module.factorial(2 * i) for i in range(11)))
    e = x ** 22 / _module.factorial(22) + _module.F(1, 10 ** 8)
    q = 10 ** 8
    return (_module.F(max(0, (s - e) * q // 1), q), _module.F(min(q, -(-(s + e) * q // 1)), q))

  def verify_70(_module):

    def atan(q):
      s = sum((_module.F((-1) ** i, (2 * i + 1) * q ** (2 * i + 1)) for i in range(8)))
      return (s, s + _module.F(1, 17 * q ** 17))
    al, au = atan(5)
    bl, bu = atan(239)
    _check(_module.F(314159265, 10 ** 8) < 16 * al - 4 * bu <= 16 * au - 4 * bl < _module.F(314159266, 10 ** 8))
    alpha = _module.F(9)
    c, s = (_module.cosine(alpha), _module.cosine(90 - alpha))
    sec = 1 / c[0]
    tanlo = s[0] / c[1]
    shallow = sec * _module.cosine((180 - alpha) / 4)[1] ** 4
    highest = _module.F(0)
    for k in range(1800):
      l = _module.F(k, 10)
      r = _module.F(k + 1, 10)
      sinlo = min(_module.cosine(abs(90 - l))[0], _module.cosine(abs(90 - r))[0])
      factor = -_module.cosine(r)[0] - tanlo * sinlo
      n = _module.cosine(l / 4)[1] ** 4
      one = n * max(0, factor, (factor + sec) / 2)
      two = n * max(0, (3 * factor + sec) / 2)
      bound = max(shallow, (2 * one + 3 * shallow) / 5, (2 * two + shallow) / 5)
      highest = max(highest, bound)
    _check(highest < _module.F(1, 3))
    return highest

  def ingredients_73(_module, keys, j, probe, coeffs):
    probes = _module.modules['moment_base'].probes
    ws = probes(j)
    _check(type(probe) is int and 0 <= probe < len(ws))
    ray, p = ws[probe]
    D = _module.dot(ray, _module.vector(p))
    e = _module.dot(ray, coeffs)
    c = sum(coeffs.values())
    K = {tuple(key): i for i, key in enumerate(keys)}

    def v(k, i, j):
      if k + 1 in (i, j):
        return {}
      return {K[k, min(i, j), max(i, j)]: 1}

    def mult(s, r):
      return {45 * k + t: a * b for k, a in s.items() for t, b in r.items()}

    def q(k):
      return _module.add(*[(a * b, v(k, i + 1, h + 1)) for i, a in coeffs.items() for h, b in coeffs.items()])
    H = v(p, 0, 0)
    S = _module.add(*[(a, v(p, 0, i + 1)) for i, a in coeffs.items()])
    P = _module.add((c, D), (-1, e))
    total = _module.add(*[(1, q(k)) for k in range(9)])
    return [mult(q(p), D), mult(S, P), mult(H, P), mult(S, D), mult(H, D), mult(total, D), D, e, c]

  def make_74(_module, keys, j, spec):
    kind, r, coeff, u, z = spec
    _check(kind in [0, 1] and isinstance(coeff, list) and (len(coeff) == 2) and all((type(i) is int for i in coeff)))
    _check(any(coeff))
    m = _module.ingredients(keys, j, r, {i: a for i, a in enumerate(coeff) if a})
    T, SP, HP, SD, HD, total, D, e, c = m
    u, z = (_module.F(u), _module.F(z))
    if kind == 0:
      R = _module.add((8, T), (2, SP), (-2 * u, HP), (-18 * z, SD), (u * u + 9 * z * z, HD))
    else:
      R = _module.add((3, total), (z * z - 9 * c * c, D), (-2 * z, e))
    den = _module.lcm(*(_module.F(v).denominator for v in R.values()))
    return {k: int(den * v) for k, v in R.items() if v}

  def cap_factors_75(_module, keys, j, parents):
    depth = [0]
    for p in parents:
      depth.append(depth[p] + 1)
    C = {4: _module.F(347, 1000), 5: _module.F(27, 64), 6: _module.F(1, 2)}[depth[j]]
    d = 1 + 1 / C
    K = {tuple(key): i for i, key in enumerate(keys)}

    def var(i, k, l):
      return {K[i, k, l]: 1} if (i, k, l) in K else {}
    H = var(j, 0, 0)
    S = var(j, 0, 1)
    T = var(j, 1, 1)
    V = _module.add(*[(1, var(i, 1, 1)) for i in range(9)])
    forms = [_module.add((1, V), (-(3 + 1 / (3 * C * C)), {0: 1})), _module.add((3, S), (-d, H)), _module.add((2, T), (-d, S))]
    for v in [_module.F(3, 2), _module.F(2), _module.F(5, 2), _module.F(3)]:
      for u in [_module.F(1, 2), _module.F(3, 2)]:
        forms.append(_module.add((8, T), (2 * u - 16 * v, S), (8 * v * v + u * u - 2 * u * d, H)))
    out = []
    for row in forms:
      den = _module.lcm(*(_module.F(v).denominator for v in row.values()))
      R = {i: int(v * den) for i, v in row.items()}
      div = _module.gcd(*R.values())
      out.append({i: v // div for i, v in R.items()})
    return out

  def cones_81(_module, keys, selected, j):
    look = {tuple(k): i for i, k in enumerate(keys)}

    def var(k, i, l):
      if k + 1 in (i, l):
        return {}
      return {look[k, min(i, l), max(i, l)]: 1}

    def prod(m, g):
      return {45 * k + r: x * y for k, x in m.items() for r, y in g.items()}
    out = []
    for w, p in _module.probes(j):
      D = _module.dot(w, _module.vector(p))
      h = var(p, 0, 0)
      HD = prod(h, D)
      e = [_module.dot(w, _module.vector(i)) for i in selected]
      G = [_module.add((1, D), (-1, u)) for u in e]
      s = [var(p, 0, i + 1) for i in selected]
      n = len(selected)
      A = [[{} for i in range(n + 2)] for k in range(n + 2)]
      B = [[{} for i in range(n + 1)] for k in range(n + 1)]
      for i, a in enumerate(selected):
        for l, b in enumerate(selected[:i + 1]):
          A[l][i] = _module.add((8, prod(var(p, a + 1, b + 1), D)), (1, prod(s[i], G[l])), (1, prod(s[l], G[i])))
          total = _module.add(*[(1, var(k, a + 1, b + 1)) for k in range(9)])
          B[l][i] = _module.add((3, prod(total, D)), (-9, D))
        A[i][n] = _module.add((-1, prod(h, G[i])))
        A[i][n + 1] = _module.add((-9, prod(s[i], D)))
        B[i][n] = e[i]
      A[n][n] = HD
      A[n + 1][n + 1] = _module.add((9, HD))
      B[n][n] = D
      out.extend((A, B))
      for i, a in enumerate(selected):
        if (p, a + 1, a + 10) not in look:
          continue
        mass = HD
        S = prod(s[i], D)
        T = prod(var(p, a + 1, a + 1), D)
        Z = prod({look[p, a + 1, a + 10]: 1}, D)
        b0 = _module.add((2, mass))
        b1 = _module.add((3, S), (-1, prod(h, G[i])))
        b2 = _module.add((4, T), (-2, prod(s[i], G[i])))
        b3 = _module.add((20, Z), (-3, prod(var(p, a + 1, a + 1), G[i])))
        out.extend(([[b1, b2], [{}, b3]], [[_module.add((4, b0), (-1, b1)), _module.add((4, b1), (-1, b2))], [{}, _module.add((4, b2), (-1, b3))]]))
    return out

  def row_82(_module, A, d):
    r = {}
    for j in range(len(d)):
      for i in range(j + 1):
        c = (1 if i == j else 2) * d[i] * d[j]
        for k, v in A[i][j].items():
          r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v}

  def append_keys_85(_module, keys, name):
    if name.endswith('_t'):
      for h in map(int, name.split('_')[0][1:]):
        keys.extend(((k, h + 1, h + 10) for k in range(9) if k != h))

  def add_rows_86(_module, keys, name, eq, pos):
    if not name.endswith('_t'):
      return
    lookup = {v: i for i, v in enumerate(keys)}
    pairs = {(a, b): i for i, (a, b) in enumerate(((a, b) for a in range(9) for b in range(a, 9)))}

    def product(s, a, b):
      t = pairs[min(a, b), max(a, b)]
      return {45 * k + t: v for k, v in s.items()}
    for h in map(int, name.split('_')[0][1:]):
      total2 = {lookup[k, h + 1, h + 1]: 1 for k in range(9) if k != h}
      totalz = {lookup[k, h + 1, h + 10]: 1 for k in range(9) if k != h}
      pos.append(_module.add((90, {0: 1}), (-20, totalz), (-3, total2)))
      for numerator in (4, 5, 6):
        pos.append(_module.add((320, totalz), (-16 * (3 * numerator - 3), total2), (30 * numerator ** 2 - 32 * (3 * numerator - 3), {0: 1})))
      for a in range(9):
        pieces = [(20, product({lookup[k, h + 1, h + 10]: 1}, a, k)) for k in range(9) if k != h]
        eq.append(_module.add(*pieces, (3, product(total2, a, h)), (6, product({0: 1}, a, h))))
      for k in range(9):
        if k == h:
          continue
        mass = {lookup[k, 0, 0]: 1}
        s = {lookup[k, 0, h + 1]: 1}
        t = {lookup[k, h + 1, h + 1]: 1}
        z = {lookup[k, h + 1, h + 10]: 1}
        pos.extend((z, _module.add((1, t), (-1, z))))
        for v in (1, 2, 3):
          pos.append(_module.add((4, z), (-2 * v, t), (v * v, s)))
          pos.append(_module.add((4, t), (-4, z), (-8 * v, s), (2 * v, t), (4 * v * v, mass), (-v * v, s)))

  def make_basis_278base(modules,tree_table,options):
    _module=SimpleNamespace()
    import math
    rows = modules['moment_base'].rows
    TREES = modules['moment_base'].TREES
    tri = [(i, j) for i in range(9) for j in range(i, 9)]
    nt = len(tri)
    pairs = {ij: i for i, ij in enumerate(tri)}
    pack=partial(pack_0,_module)
    cleaner=partial(cleaner_1,_module)
    dot=partial(dot_2,_module)
    t=partial(t_3,_module)
    model=partial(variant_model_8,0,_module)
    _module.__dict__.update(locals())
    return _module

  def make_moment_base_278base(modules,tree_table,options):
    _module=SimpleNamespace()
    'Independently verify root-support branches using integer facet-moment Gram forms.'
    from itertools import combinations_with_replacement
    from functools import reduce
    from math import gcd
    from pathlib import Path
    import gzip
    import json
    import sys
    N = 9
    pairs = list(combinations_with_replacement(range(N), 2))
    dim = len(pairs)
    ix=partial(ix_5,_module)
    sum_forms=partial(sum_forms_6,_module)
    vector=partial(vector_7,_module)
    dot=partial(dot_8,_module)
    normal=partial(normal_9,_module)
    gram_rows=partial(variant_gram_rows_20,0,_module)
    import os
    TREES = tree_table
    TREE = options['tree']
    forced=partial(forced_11,_module)
    adjacencies=partial(adjacencies_12,_module)
    extra = []
    ranks = []
    region = None
    sharper = False
    group = False
    configure=partial(configure_13,_module)
    probes=partial(probes_14,_module)
    rows=partial(variant_rows_42,0,_module)
    _module.__dict__.update(locals())
    return _module

  def make_rules_278base(modules,tree_table,options):
    _module=SimpleNamespace()
    add = modules['moment_base'].sum_forms
    dot = modules['moment_base'].dot
    vector = modules['moment_base'].vector
    ix = modules['moment_base'].ix
    ray_rows=partial(ray_rows_16,_module)
    apex_rows=partial(apex_rows_17,_module)
    _module.__dict__.update(locals())
    return _module

  def make_mixed_rays_278base(modules,tree_table,options):
    _module=SimpleNamespace()
    'Exact facet and volume covariance tangents for signed functions of several slacks.'
    from itertools import combinations
    dot = modules['moment_base'].dot
    add = modules['moment_base'].sum_forms
    vector = modules['moment_base'].vector
    mixed_ray_rows=partial(mixed_ray_rows_18,_module)
    _module.__dict__.update(locals())
    return _module

  def make_ranges_278base(modules,tree_table,options):
    _module=SimpleNamespace()
    'Facet slack rows from an attained zero and a second, explicitly known value.'
    add = modules['moment_base'].sum_forms
    dot = modules['moment_base'].dot
    vector = modules['moment_base'].vector
    scalar_rows=partial(scalar_rows_19,_module)
    ray_range_rows=partial(variant_ray_range_rows_52,0,_module)
    _module.__dict__.update(locals())
    return _module

  def make_basis_last(modules,tree_table,options):
    _module=SimpleNamespace()
    import math
    rows = modules['moment_base'].rows
    TREES = modules['moment_base'].TREES
    tri = [(i, j) for i in range(9) for j in range(i, 9)]
    nt = len(tri)
    pairs = {ij: i for i, ij in enumerate(tri)}
    pack=partial(pack_0,_module)
    cleaner=partial(cleaner_1,_module)
    dot=partial(dot_2,_module)
    t=partial(t_3,_module)
    model=partial(variant_model_8,1,_module)
    _module.__dict__.update(locals())
    return _module

  def make_interval_cuts_last(modules,tree_table,options):
    _module=SimpleNamespace()
    'Linear consequences of attained ranges for facet second moments and bulk covariance.'
    from math import gcd, lcm
    from fractions import Fraction as F
    from pathlib import Path
    import gzip, json
    mb = modules['moment_base']
    check = modules['interval_ranges'].check
    from functools import cache
    load=cache(partial(variant_load_54,0,_module))
    normalize=partial(normalize_23,_module)
    options=partial(options_24,_module)
    _module.__dict__.update(locals())
    return _module

  def make_moment_base_last(modules,tree_table,options):
    _module=SimpleNamespace()
    'Independently verify root-support branches using integer facet-moment Gram forms.'
    from itertools import combinations_with_replacement
    from functools import reduce
    from math import gcd
    from pathlib import Path
    import gzip
    import json
    import sys
    N = 9
    pairs = list(combinations_with_replacement(range(N), 2))
    dim = len(pairs)
    ix=partial(ix_5,_module)
    sum_forms=partial(sum_forms_6,_module)
    vector=partial(vector_7,_module)
    dot=partial(dot_8,_module)
    normal=partial(normal_9,_module)
    gram_rows=partial(variant_gram_rows_20,0,_module)
    import os
    TREES = tree_table
    TREE = options['tree']
    EXTRA = options.get('extra', [])
    forced=partial(forced_11,_module)
    adjacencies=partial(adjacencies_12,_module)
    historical_probes=partial(historical_probes_25,_module)
    rows=partial(variant_rows_42,1,_module)
    proven_adjacencies=partial(variant_proven_adjacencies_62,0,_module)
    ID_CUTS = options.get('idcuts', [])
    ancestor_forms=partial(ancestor_forms_28,_module)
    RANGE_PICKS = options.get('ranges', [])
    BOX_PICKS = options.get('box', [])
    NORM_SIDE = 0
    probes=partial(probes_29,_module)
    _module.__dict__.update(locals())
    return _module

  def make_interval_ranges_last(modules,tree_table,options):
    _module=SimpleNamespace()
    'Certify attained values of linear functions on facets by rational Gram bounds.'
    from fractions import Fraction as F
    import json, gzip
    from pathlib import Path
    from collections import defaultdict
    mb = modules['moment_base']
    sides=partial(sides_30,_module)
    forms=partial(forms_31,_module)
    matrix=partial(matrix_32,_module)
    form_for=partial(form_for_33,_module)
    check=partial(check_34,_module)
    _module.__dict__.update(locals())
    return _module

  def make_check_last(modules,tree_table,options):
    _module=SimpleNamespace()
    definite=partial(definite_35,_module)
    _module.__dict__.update(locals())
    return _module

  def make_boxcuts_last(modules,tree_table,options):
    _module=SimpleNamespace()
    'Mass, first-moment and signed pair inequalities for the lifted simplex boxes.'
    from itertools import combinations_with_replacement, product
    from fractions import Fraction as F
    from math import gcd, lcm
    add = modules['moment_base'].sum_forms
    options=partial(options_36,_module)
    _module.__dict__.update(locals())
    return _module

  def make_identity_rows_last(modules,tree_table,options):
    _module=SimpleNamespace()
    'Screen exact column-cap consequences of S² + S = 4H 1^T.'
    from itertools import combinations
    cut=partial(cut_37,_module)
    more=partial(more_38,_module)
    _module.__dict__.update(locals())
    return _module

  def make_cap_last(modules,tree_table,options):
    _module=SimpleNamespace()
    'Necessary volume moment bounds for the nonnegative affine slacks.'
    scalar_caps=partial(scalar_caps_39,_module)
    cross_ray_rows=partial(cross_ray_rows_40,_module)
    residual_upper20=partial(residual_upper20_41,_module)
    _module.__dict__.update(locals())
    return _module

  def make_signed_wall_rows_easy(modules,tree_table,options):
    _module=SimpleNamespace()
    'Generate rank-one tests of signed degree-two facet Christoffel bounds.'
    from itertools import combinations_with_replacement
    rows=partial(rows_42,_module)
    blocks=partial(blocks_43,_module)
    _module.__dict__.update(locals())
    return _module

  def make_basis_easy(modules,tree_table,options):
    _module=SimpleNamespace()
    import math
    rows = modules['moment_base'].rows
    TREES = modules['moment_base'].TREES
    tri = [(i, j) for i in range(9) for j in range(i, 9)]
    nt = len(tri)
    pairs = {ij: i for i, ij in enumerate(tri)}
    pack=partial(pack_0,_module)
    cleaner=partial(cleaner_1,_module)
    dot=partial(dot_2,_module)
    t=partial(t_3,_module)
    model=partial(variant_model_8,2,_module)
    _module.__dict__.update(locals())
    return _module

  def make_both_ends_easy(modules,tree_table,options):
    _module=SimpleNamespace()
    'Covariance tangents from the two ends of a three-dimensional projection.'
    dot = modules['moment_base'].dot
    vector = modules['moment_base'].vector
    add = modules['moment_base'].sum_forms
    rows=partial(rows_45,_module)
    _module.__dict__.update(locals())
    return _module

  def make_moment_base_easy(modules,tree_table,options):
    _module=SimpleNamespace()
    'Independently verify root-support branches using integer facet-moment Gram forms.'
    from itertools import combinations_with_replacement
    from functools import reduce
    from math import gcd
    from pathlib import Path
    import gzip
    import json
    import sys
    N = 9
    pairs = list(combinations_with_replacement(range(N), 2))
    dim = len(pairs)
    ix=partial(ix_5,_module)
    sum_forms=partial(sum_forms_6,_module)
    vector=partial(vector_7,_module)
    dot=partial(dot_8,_module)
    normal=partial(normal_9,_module)
    gram_rows=partial(variant_gram_rows_20,0,_module)
    import os
    TREES = tree_table
    TREE = options['tree']
    EXTRA = options.get('extra', [])
    CUT4 = options.get('cut4', [])
    MORE = options.get('more', False)
    GPHASE = options.get('gphase', [])
    CUBIC = options.get('cubic', [])
    PHASE = options.get('phase', [])
    SHARPRES = bool(int('0'))
    ANCESTOR = options.get('ancestor', False)
    PRODUCTSPECS = json.loads('[]')
    PRODUCTS = json.loads('[]')
    RANGEPICKS = json.loads('[]')
    SIGNEDBLOCKS = json.loads('[]')
    SIGNEDWALL = options.get('signedwall', [])
    PAIR = options.get('pair', False)
    BOTH = options.get('both', False)
    ORDER = options.get('order', [])
    topology=partial(topology_46,_module)
    forced=partial(forced_47,_module)
    adjacencies=partial(adjacencies_48,_module)
    probes=partial(probes_49,_module)
    rows=partial(variant_rows_42,2,_module)
    ancestor_forms=partial(ancestor_forms_28,_module)
    _module.__dict__.update(locals())
    return _module

  def make_pyramid4_easy(modules,tree_table,options):
    _module=SimpleNamespace()
    'Cone-volume cap for vertical facets of {(x,t): x in P, 0<=t<=q(x)}.'
    from fractions import Fraction as F
    from math import lcm, gcd
    from functools import reduce
    GRID5 = (F(-1, 3), F(0), F(1, 4), F(1, 2), F(3, 4), F(1))
    scalar=partial(variant_scalar_98,0,_module)
    options=partial(variant_options_100,0,_module)
    preferred=partial(variant_preferred_102,0,_module)
    _module.__dict__.update(locals())
    return _module

  def make_ranges_easy(modules,tree_table,options):
    _module=SimpleNamespace()
    'Facet slack rows from an attained zero and a second, explicitly known value.'
    add = modules['moment_base'].sum_forms
    dot = modules['moment_base'].dot
    vector = modules['moment_base'].vector
    scalar_rows=partial(scalar_rows_19,_module)
    ray_range_rows=partial(variant_ray_range_rows_52,1,_module)
    _module.__dict__.update(locals())
    return _module

  def make_product_rows_easy(modules,tree_table,options):
    _module=SimpleNamespace()
    'Face and signed-wall quadratic forms localized by nonnegative Gram rows.'
    scalar=partial(scalar_55,_module)
    rows=partial(rows_56,_module)
    _module.__dict__.update(locals())
    return _module

  def make_pair_rays_easy(modules,tree_table,options):
    _module=SimpleNamespace()
    from itertools import combinations
    dot = modules['moment_base'].dot
    vector = modules['moment_base'].vector
    add = modules['moment_base'].sum_forms
    rows=partial(rows_57,_module)
    _module.__dict__.update(locals())
    return _module

  def make_range_cuts_easy(modules,tree_table,options):
    _module=SimpleNamespace()
    'Linear consequences of attained ranges for facet second moments and bulk covariance.'
    from math import gcd, lcm
    from fractions import Fraction as F
    from pathlib import Path
    import gzip, json
    mb = modules['moment_base']
    check = modules['range_proof'].check
    from functools import cache
    load=cache(partial(variant_load_54,1,_module))
    normalize=partial(normalize_23,_module)
    options=partial(options_24,_module)
    _module.__dict__.update(locals())
    return _module

  def make_basis_weighted(modules,tree_table,options):
    _module=SimpleNamespace()
    import math
    rows = modules['moment_base'].rows
    TREES = modules['moment_base'].TREES
    tri = [(i, j) for i in range(9) for j in range(i, 9)]
    nt = len(tri)
    pairs = {ij: i for i, ij in enumerate(tri)}
    pack=partial(pack_0,_module)
    cleaner=partial(cleaner_1,_module)
    dot=partial(dot_2,_module)
    t=partial(t_3,_module)
    model=partial(variant_model_8,3,_module)
    _module.__dict__.update(locals())
    return _module

  def make_moment_base_weighted(modules,tree_table,options):
    _module=SimpleNamespace()
    'Independently verify root-support branches using integer facet-moment Gram forms.'
    from itertools import combinations_with_replacement
    from functools import reduce
    from math import gcd
    from pathlib import Path
    import gzip
    import json
    import sys
    N = 9
    pairs = list(combinations_with_replacement(range(N), 2))
    dim = len(pairs)
    ix=partial(ix_5,_module)
    sum_forms=partial(sum_forms_6,_module)
    vector=partial(vector_7,_module)
    dot=partial(dot_8,_module)
    normal=partial(normal_9,_module)
    gram_rows=partial(variant_gram_rows_20,0,_module)
    import os
    TREES = tree_table
    TREE = options['tree']
    EXTRA = options.get('extra', [])
    CUT4 = options.get('cut4', [])
    MORE = options.get('more', False)
    PAIR = options.get('pair', False)
    forced=partial(forced_11,_module)
    adjacencies=partial(adjacencies_12,_module)
    probes=partial(probes_49,_module)
    rows=partial(variant_rows_42,1,_module)
    _module.__dict__.update(locals())
    return _module

  def make_pyramid4_weighted(modules,tree_table,options):
    _module=SimpleNamespace()
    'Cone-volume cap for vertical facets of {(x,t): x in P, 0<=t<=q(x)}.'
    from fractions import Fraction as F
    from math import lcm, gcd
    from functools import reduce
    scalar=partial(variant_scalar_98,1,_module)
    options=partial(variant_options_100,1,_module)
    preferred=partial(variant_preferred_102,1,_module)
    _module.__dict__.update(locals())
    return _module

  def make_basis_height(modules,tree_table,options):
    _module=SimpleNamespace()
    import math
    rows = modules['moment_base'].rows
    TREES = modules['moment_base'].TREES
    tri = [(i, j) for i in range(9) for j in range(i, 9)]
    nt = len(tri)
    pairs = {ij: i for i, ij in enumerate(tri)}
    pack=partial(pack_0,_module)
    cleaner=partial(cleaner_1,_module)
    dot=partial(dot_2,_module)
    t=partial(t_3,_module)
    model=partial(variant_model_8,4,_module)
    _module.__dict__.update(locals())
    return _module

  def make_envelope_height(modules,tree_table,options):
    _module=SimpleNamespace()
    'Outward root-projection and moment-weight enclosures for a marked tree.'
    from functools import cache
    from decimal import Decimal
    from fractions import Fraction as F
    from math import floor, ceil, gcd, lcm
    add = modules['moment_base'].sum_forms
    cosine = modules['angle_bound'].cosine
    bounds=cache(partial(bounds_64,_module))
    options=partial(options_65,_module)
    _module.__dict__.update(locals())
    return _module

  def make_moment_base_height(modules,tree_table,options):
    _module=SimpleNamespace()
    'Independently verify root-support branches using integer facet-moment Gram forms.'
    from itertools import combinations_with_replacement
    from functools import reduce
    from math import gcd
    from pathlib import Path
    import gzip
    import json
    import sys
    N = 9
    pairs = list(combinations_with_replacement(range(N), 2))
    dim = len(pairs)
    ix=partial(ix_5,_module)
    sum_forms=partial(sum_forms_6,_module)
    vector=partial(vector_7,_module)
    dot=partial(dot_8,_module)
    normal=partial(normal_9,_module)
    gram_rows=partial(variant_gram_rows_20,0,_module)
    import os
    TREES = tree_table
    TREE = options['tree']
    EXTRA = options.get('extra', [])
    CUT4 = options.get('cut4', [])
    TANGENTS = options.get('tangents', [])
    ENVELOPE = options.get('envelope', [])
    CAPPED = options.get('capped', [])
    forced=partial(forced_11,_module)
    adjacencies=partial(adjacencies_12,_module)
    probes=partial(probes_66,_module)
    rows=partial(variant_rows_42,3,_module)
    proven_adjacencies=partial(variant_proven_adjacencies_62,1,_module)
    _module.__dict__.update(locals())
    return _module

  def make_angle_bound_height(modules,tree_table,options):
    _module=SimpleNamespace()
    'A dimension-independent moment cap excludes the depth-five tail in shape 205.'
    from fractions import Fraction as F
    from functools import cache
    from math import factorial
    cosine=cache(partial(cosine_69,_module))
    verify=partial(verify_70,_module)
    _module.__dict__.update(locals())
    return _module

  def make_pyramid4_height(modules,tree_table,options):
    _module=SimpleNamespace()
    'Cone-volume cap for vertical facets of {(x,t): x in P, 0<=t<=q(x)}.'
    from fractions import Fraction as F
    from math import lcm, gcd
    from functools import reduce
    scalar=partial(variant_scalar_98,2,_module)
    options=partial(variant_options_100,2,_module)
    _module.__dict__.update(locals())
    return _module

  def make_adaptive_rows_height(modules,tree_table,options):
    _module=SimpleNamespace()
    from fractions import Fraction as F
    from math import lcm, gcd
    dot = modules['moment_base'].dot
    vector = modules['moment_base'].vector
    add = modules['moment_base'].sum_forms
    ingredients=partial(ingredients_73,_module)
    make=partial(make_74,_module)
    _module.__dict__.update(locals())
    return _module

  def make_phase_caps_height(modules,tree_table,options):
    _module=SimpleNamespace()
    'Scalar consequences of the depth-limited antipodal root of the primal ray.'
    from fractions import Fraction as F
    from math import lcm, gcd
    add = modules['moment_base'].sum_forms
    cap_factors=partial(cap_factors_75,_module)
    _module.__dict__.update(locals())
    return _module

  def make_basis_legacy(modules,tree_table,options):
    _module=SimpleNamespace()
    import math
    rows = modules['moment_base'].rows
    TREES = modules['moment_base'].TREES
    tri = [(i, j) for i in range(9) for j in range(i, 9)]
    nt = len(tri)
    pairs = {ij: i for i, ij in enumerate(tri)}
    pack=partial(pack_0,_module)
    cleaner=partial(cleaner_1,_module)
    dot=partial(dot_2,_module)
    t=partial(t_3,_module)
    model=partial(variant_model_8,5,_module)
    _module.__dict__.update(locals())
    return _module

  def make_moment_base_legacy(modules,tree_table,options):
    _module=SimpleNamespace()
    'Independently verify root-support branches using integer facet-moment Gram forms.'
    from itertools import combinations_with_replacement
    from functools import reduce
    from math import gcd
    from pathlib import Path
    import gzip
    import json
    import sys
    N = 9
    pairs = list(combinations_with_replacement(range(N), 2))
    dim = len(pairs)
    ix=partial(ix_5,_module)
    sum_forms=partial(sum_forms_6,_module)
    vector=partial(vector_7,_module)
    dot=partial(dot_8,_module)
    normal=partial(normal_9,_module)
    gram_rows=partial(variant_gram_rows_20,0,_module)
    import os
    TREES = tree_table
    TREE = options['tree']
    EXTRA = options.get('extra', [])
    CUT4 = options.get('cut4', [])
    MORE = options.get('more', False)
    forced=partial(forced_11,_module)
    adjacencies=partial(adjacencies_12,_module)
    probes=partial(probes_49,_module)
    rows=partial(variant_rows_42,1,_module)
    _module.__dict__.update(locals())
    return _module

  def make_basis_j8(modules,tree_table,options):
    _module=SimpleNamespace()
    import math
    rows = modules['moment_base'].rows
    TREES = modules['moment_base'].TREES
    tri = [(i, j) for i in range(9) for j in range(i, 9)]
    nt = len(tri)
    pairs = {ij: i for i, ij in enumerate(tri)}
    pack=partial(pack_0,_module)
    cleaner=partial(cleaner_1,_module)
    dot=partial(dot_2,_module)
    t=partial(t_3,_module)
    model=partial(variant_model_8,6,_module)
    _module.__dict__.update(locals())
    return _module

  def make_moment_base_j8(modules,tree_table,options):
    _module=SimpleNamespace()
    'Independently verify root-support branches using integer facet-moment Gram forms.'
    from itertools import combinations_with_replacement
    from functools import reduce
    from math import gcd
    from pathlib import Path
    import gzip
    import json
    import sys
    N = 9
    pairs = list(combinations_with_replacement(range(N), 2))
    dim = len(pairs)
    ix=partial(ix_5,_module)
    sum_forms=partial(sum_forms_6,_module)
    vector=partial(vector_7,_module)
    dot=partial(dot_8,_module)
    normal=partial(normal_9,_module)
    gram_rows=partial(variant_gram_rows_20,0,_module)
    import os
    TREES = tree_table
    TREE = options['tree']
    EXTRA = options.get('extra', [])
    CUT4 = options.get('cut4', [])
    MORE = options.get('more', False)
    GPHASE = options.get('gphase', [])
    PHASE = options.get('phase', [])
    PAIR = options.get('pair', False)
    BOTH = options.get('both', False)
    ORDER = options.get('order', [])
    topology=partial(topology_46,_module)
    forced=partial(forced_47,_module)
    adjacencies=partial(adjacencies_48,_module)
    probes=partial(probes_49,_module)
    rows=partial(variant_rows_42,2,_module)
    _module.__dict__.update(locals())
    return _module

  def make_pyramid4_j8(modules,tree_table,options):
    _module=SimpleNamespace()
    'Cone-volume cap for vertical facets of {(x,t): x in P, 0<=t<=q(x)}.'
    from fractions import Fraction as F
    from math import lcm, gcd
    from functools import reduce
    GRID5 = (F(-1, 3), F(0), F(1, 4), F(1, 2), F(3, 4), F(1))
    scalar=partial(variant_scalar_98,3,_module)
    options=partial(variant_options_100,3,_module)
    preferred=partial(variant_preferred_102,2,_module)
    _module.__dict__.update(locals())
    return _module

  def make_continuous_cones_279(modules,tree_table,options):
    _module=SimpleNamespace()
    'LMIs enforcing the facet and covariance moment tangents in all directions simultaneously.'
    probes = modules['moment_base'].probes
    dot = modules['moment_base'].dot
    vector = modules['moment_base'].vector
    add = modules['moment_base'].sum_forms
    cones=partial(cones_81,_module)
    row=partial(row_82,_module)
    _module.__dict__.update(locals())
    return _module

  def make_moment_base_279(modules,tree_table,options):
    _module=SimpleNamespace()
    'Independently verify root-support branches using integer facet-moment Gram forms.'
    from itertools import combinations_with_replacement
    from functools import reduce
    from math import gcd
    from pathlib import Path
    import gzip
    import json
    import sys
    N = 9
    pairs = list(combinations_with_replacement(range(N), 2))
    dim = len(pairs)
    ix=partial(ix_5,_module)
    sum_forms=partial(sum_forms_6,_module)
    vector=partial(vector_7,_module)
    dot=partial(dot_8,_module)
    normal=partial(normal_9,_module)
    gram_rows=partial(variant_gram_rows_20,0,_module)
    import os
    TREES = tree_table
    TREE = options['tree']
    forced=partial(forced_11,_module)
    adjacencies=partial(adjacencies_12,_module)
    probes=partial(probes_83,_module)
    rows=partial(variant_rows_42,0,_module)
    _module.__dict__.update(locals())
    return _module

  def make_basis_279(modules,tree_table,options):
    _module=SimpleNamespace()
    import math
    rows = modules['moment_base'].rows
    TREES = modules['moment_base'].TREES
    tri = [(i, j) for i in range(9) for j in range(i, 9)]
    nt = len(tri)
    pairs = {ij: i for i, ij in enumerate(tri)}
    pack=partial(pack_0,_module)
    cleaner=partial(cleaner_1,_module)
    dot=partial(dot_2,_module)
    t=partial(t_3,_module)
    model=partial(variant_model_8,7,_module)
    _module.__dict__.update(locals())
    return _module

  def make_cubic_279(modules,tree_table,options):
    _module=SimpleNamespace()
    'Diagonal third facet moments Z=H E[s^3]/4 and exact divergence.'
    add = modules['moment_base'].sum_forms
    append_keys=partial(append_keys_85,_module)
    add_rows=partial(add_rows_86,_module)
    _module.__dict__.update(locals())
    return _module

  def make_basis_283(modules,tree_table,options):
    _module=SimpleNamespace()
    import math
    rows = modules['moment_base'].rows
    TREES = modules['moment_base'].TREES
    tri = [(i, j) for i in range(9) for j in range(i, 9)]
    nt = len(tri)
    pairs = {ij: i for i, ij in enumerate(tri)}
    pack=partial(pack_0,_module)
    cleaner=partial(cleaner_1,_module)
    dot=partial(dot_2,_module)
    t=partial(t_3,_module)
    model=partial(variant_model_8,8,_module)
    _module.__dict__.update(locals())
    return _module

  def make_ranges_283(modules,tree_table,options):
    _module=SimpleNamespace()
    'Facet slack rows from an attained zero and a second, explicitly known value.'
    add = modules['moment_base'].sum_forms
    dot = modules['moment_base'].dot
    vector = modules['moment_base'].vector
    scalar_rows=partial(scalar_rows_19,_module)
    ray_range_rows=partial(variant_ray_range_rows_52,2,_module)
    _module.__dict__.update(locals())
    return _module

  def make_basis_284(modules,tree_table,options):
    _module=SimpleNamespace()
    import math
    rows = modules['moment_base'].rows
    TREES = modules['moment_base'].TREES
    tri = [(i, j) for i in range(9) for j in range(i, 9)]
    nt = len(tri)
    pairs = {ij: i for i, ij in enumerate(tri)}
    pack=partial(pack_0,_module)
    cleaner=partial(cleaner_1,_module)
    dot=partial(dot_2,_module)
    t=partial(t_3,_module)
    model=partial(variant_model_8,9,_module)
    _module.__dict__.update(locals())
    return _module

  def make_basis_285(modules,tree_table,options):
    _module=SimpleNamespace()
    import math
    rows = modules['moment_base'].rows
    TREES = modules['moment_base'].TREES
    tri = [(i, j) for i in range(9) for j in range(i, 9)]
    nt = len(tri)
    pairs = {ij: i for i, ij in enumerate(tri)}
    pack=partial(pack_0,_module)
    cleaner=partial(cleaner_1,_module)
    dot=partial(dot_2,_module)
    t=partial(t_3,_module)
    model=partial(variant_model_8,10,_module)
    _module.__dict__.update(locals())
    return _module

  def make_moment_base_285(modules,tree_table,options):
    _module=SimpleNamespace()
    'Independently verify root-support branches using integer facet-moment Gram forms.'
    from itertools import combinations_with_replacement
    from functools import reduce
    from math import gcd
    from pathlib import Path
    import gzip
    import json
    import sys
    N = 9
    pairs = list(combinations_with_replacement(range(N), 2))
    dim = len(pairs)
    ix=partial(ix_5,_module)
    sum_forms=partial(sum_forms_6,_module)
    vector=partial(vector_7,_module)
    dot=partial(dot_8,_module)
    normal=partial(normal_9,_module)
    gram_rows=partial(variant_gram_rows_20,1,_module)
    import os
    TREES = tree_table
    TREE = options['tree']
    forced=partial(forced_11,_module)
    adjacencies=partial(adjacencies_12,_module)
    probes=partial(probes_83,_module)
    rows=partial(variant_rows_42,0,_module)
    _module.__dict__.update(locals())
    return _module

  def read(data):
    raw = data if data[:3] == b'NC1' else lzma.decompress(data)
    if raw[:3] != b'NC1':
      return json.loads(raw)
    it = iter(raw[3:])

    def var():
      result = 0
      offset = 0
      while True:
        t = next(it)
        result |= t % 128 << offset
        if t < 128:
          return result
        offset += 7

    def signed():
      n = var()
      return n // 2 if n % 2 == 0 else -(n // 2) - 1
    j = var()
    name = bytes((next(it) for _ in range(var()))).decode()
    p = signed()
    rows = []
    for k in (0, 1):
      last = -1
      for _ in range(var()):
        last += var() + 1
        rows.append([k, last])
    cones = [[var(), var()] for _ in range(var())]
    seed = [0] * var()
    last = -1
    for _ in range(var()):
      last += var() + 1
      seed[last] = signed()
    _check(next(it, None) is None)
    return [j, name, p, rows, cones, seed]
  def block_labels(name, kind, index):
    labels = [int(h) for h in name.split('_')[0][1:]]
    if kind == 3:
      cones = [(face, h) for h in labels for face in range(9) if face != h]
      face, h = cones[index]
      return (face, [0, h + 1])
    _check(kind == 4 and 0 <= index < 9)
    return (index, [0] + [h + 1 for h in labels if h != index])
  def residual_bound(keys):
    groups = {}
    for k, (face, a, b) in enumerate(keys[1:], 1):
      _check(a >= 0 and b >= a)
      groups.setdefault((a, b), []).append(k)
    diag = np.array([a == b for a in range(9) for b in range(a, 9)])
    off = ~diag

    def upper(r):
      arr = np.asarray(r).reshape(-1, 45)
      lo = 60 * arr[0].copy()
      hi = lo.copy()
      for (a, b), idx in groups.items():
        z = np.sort(arr[idx], axis=0)
        if a == b == 0:
          low = 45 * z[:4].sum(axis=0)
          high = 45 * z[-4:].sum(axis=0)
        elif a == 0:
          low = 72 * z[:2].sum(axis=0) + 36 * z[2]
          high = 72 * z[-2:].sum(axis=0) + 36 * z[-3]
        else:
          bot = 200 if a == b else 80
          low = np.minimum(bot * z[0], 360 * z[0])
          high = np.maximum(bot * z[-1], 360 * z[-1])
        lo += low
        hi += high
      return hi[0] + np.maximum(hi[diag][1:], 0).sum() + np.maximum(hi[off], -lo[off]).sum()
    return upper
  def process(modules,raw,steps):
    model=modules["basis"].model
    tri=modules["basis"].tri
    def resolver(keys, pos, tri, name, j):
      extra = None

      def slots(k, i):
        nonlocal extra
        _check(type(i) == int and i >= 0)
        if k == 2:
          return (9, lambda a, b: {45 * t + tri.index((a, b)): z for t, z in pos[i].items()})
        if k == 5 and (not name.endswith(('_c', '_t'))):
          wall_blocks = modules['signed_wall_rows'].blocks
          ds = [int(t) for t in name.split('_')[0][1:]]
          _check(i < 9)
          M = wall_blocks(keys, i, ds)
          return (9 * len(M), lambda a, b: {45 * t + tri.index(tuple(sorted((a % 9, b % 9)))): v for t, v in M[a // 9][b // 9].items()})
        if k == 5:
          _check(name.endswith(('_c', '_t')))
          if extra is None:
            cones = modules['continuous_cones'].cones
            extra = cones(keys, list(map(int, name.split('_')[0][1:])), j)
          M = extra[i]
          return (len(M), lambda a, b: M[a][b])
        face, ds = block_labels(name, k, i)
        specs = [[keys.index((face, min(a, b), max(a, b))) for b in ds] for a in ds]
        return (9 * len(ds), lambda a, b: {45 * specs[a // 9][b // 9] + tri.index(tuple(sorted((a % 9, b % 9)))): 1})
      return slots

    def check(j, name, tags, blocks, nfree, nlinear, y):
      keys, eq, rs, pos = model(j, name)
      rs = [dict(r) for r in sorted(set((tuple(sorted(r.items())) for r in rs)))]
      residual = [0] * (45 * len(keys))
      den = 10 ** 20
      for val, (kind, i, s) in zip(y[:nlinear], tags[:nlinear]):
        w = int(round(val * den / s))
        _check(kind in (0, 1) and (kind == 0 or w >= 0))
        for t, h in (eq, rs)[kind][i].items():
          residual[t] += w * h
      slots = resolver(keys, pos, tri, name, j)
      for start, m, s, pairs in blocks:
        k, i = tags[start][:2]
        M = np.zeros((m, m))
        for h, (a, b) in enumerate(pairs):
          M[a, b] = M[b, a] = y[start + h] / (s * (math.sqrt(2) if a != b else 1))
        eig, U = np.linalg.eigh(M)
        L = np.asarray([[int(round(x * 10 ** 10)) for x in r] for r in U * np.sqrt(np.maximum(0, eig))], dtype=object)
        P = L @ L.T
        dim, row_for = slots(k, i)
        _check(m == dim)
        for a, b in pairs:
          z = int(P[a, b]) * (1 + (a != b))
          for t, v in row_for(a, b).items():
            residual[t] += z * v
      gap = -int(residual_bound(keys)(np.asarray(residual, dtype=object)))
      _check(gap > 0)
      print('verified exact residual', gap, '/', 60 * den, flush=True)

    def replay(raw, steps):
      j, name, p, linear, cones, seed = read(raw)
      keys, eq, rs, pos = model(j, name)
      rs = [dict(r) for r in sorted(set((tuple(sorted(r.items())) for r in rs)))]
      n = len(keys) * 45
      tags = []
      blocks = []
      I = []
      J = []
      V = []
      groups = {}
      batches = {}

      def append(tag, row, coeff, sc):
        c = len(tags)
        tags.append(tag)
        slots = list(row)
        vals = [row[t] * coeff / sc for t in slots]
        I.extend(slots)
        J.extend([c] * len(slots))
        V.extend(vals)
        groups.setdefault(len(slots), []).append((slots, vals))
      for k, i in linear:
        _check(k in (0, 1) and i >= 0)
        row = (eq, rs)[k][i]
        s = max(map(abs, row.values()))
        append([k, i, s], row, 1.0, s)
      nfree = sum((k == 0 for k, i in linear))
      nlinear = len(linear)
      _check(all((t[0] == 0 for t in tags[:nfree])))
      slots = resolver(keys, pos, tri, name, j)
      for k, i in cones:
        m, row_for = slots(k, i)
        pairs = [(a, b) for b in range(m) for a in range(b + 1)]
        spec = [row_for(a, b) for a, b in pairs]
        s = max((abs(z) for r in spec for z in r.values()))
        start = len(tags)
        blocks.append((start, m, s, pairs))
        batches.setdefault(m, []).append(start)
        for (a, b), r in zip(pairs, spec):
          append([k, i, a, b, s], r, math.sqrt(2) if a != b else 1.0, s)
      gram = np.zeros((n, n))
      for width, group in groups.items():
        if not width:
          continue
        ii, vv = map(np.array, zip(*group))
        for a in range(width):
          for b in range(width):
            np.add.at(gram, (ii[:, a], ii[:, b]), vv[:, a] * vv[:, b])
      diag = np.sqrt(np.maximum(gram.diagonal(), 1.0))
      gram /= diag[:, None]
      gram /= diag[None, :]
      gram.flat[::len(gram) + 1] += 1e-08
      inv = np.linalg.inv(gram)
      inv /= diag[:, None]
      inv /= diag[None, :]
      del gram
      I, J, V = map(np.asarray, (I, J, V))
      b = np.zeros(n)
      b[0] = -2.0 ** int('0')

      def fwd(x):
        return np.bincount(I, V * x[J], minlength=n)

      def rev(z):
        return np.bincount(J, V * z[I], minlength=len(tags))
      batch = []
      for m, starts in batches.items():
        bb, aa = np.tril_indices(m)
        ix = np.asarray(starts)[:, None] + np.arange(len(aa))
        batch.append((ix, aa, bb, np.where(aa == bb, 1.0, math.sqrt(2)), m))

      def cone(x):
        y = x.copy()
        y[nfree:nlinear] = np.maximum(0, y[nfree:nlinear])
        for ix, a, b, h, m in batch:
          M = np.zeros((len(ix), m, m))
          M[:, b, a] = M[:, a, b] = x[ix] / h
          u, Q = np.linalg.eigh(M)
          P = Q * np.maximum(u[:, None, :], 0) @ Q.transpose(0, 2, 1)
          y[ix] = P[:, a, b] * h
        return y
      x = np.asarray(seed, dtype=float) / 2.0 ** p
      _check(x.shape == (len(tags),))
      x += rev(inv @ (b - fwd(x)))
      upper = residual_bound(keys)
      history = []
      for t in range(steps + 1):
        y = cone(x)
        r = fwd(y)
        gap = -upper(r) / 60
        if gap > 0.001:
          check(j, name, tags, blocks, nfree, nlinear, y)
          print('iterations', t, flush=True)
          return
        v = 2 * y - x
        delta = 1.6 * (v + rev(inv @ (b - fwd(v))) - y)
        nxt = x + delta
        if len(history) >= 5 and t % 4 == 0:
          F = np.stack([q - delta for _, q in history], axis=1)
          H = F.T @ F
          H.flat[::len(H) + 1] += 1e-12 * max(1.0, H.trace())
          coef = np.linalg.solve(H, F.T @ delta)
          step = np.stack([a + q - nxt for a, q in history], axis=1) @ coef
          if np.linalg.norm(step) < 200 * np.linalg.norm(delta):
            nxt -= step
        history.append((x, delta))
        history = history[-6:]
        x = nxt
      raise ValueError('precision or iteration count insufficient')
    replay(raw,steps)

  interval_tables={(t,j):v for t,j,v in json.loads(lzma.decompress(base64.b85decode('{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;8b!8R9yfq;KXh_Wlr;?xDENtd-8%+Fjq$11Hu)DQ?=A3dSfF132J%ANXi4JyO;=%qZb5|SS7z8<!r!kw+X8>f3JO1sHm3Z?!;SE@f#sGiy<%gc7O!_sBK|W3H>SB*ZBTO_k*o7Z3RTtKtY2f7-L!V$CwavHMDwn?FB?Ok@Sz3VUjbow{_-JSo}{w9PZ)GxWNpvx8rF)qJJbzD>DbRL|BTvecn(u!XJ>>SgQ{N#{)VDNWRAmaY5*z7hOtDV*x%1cCXhdD|F}gNXg_lEUW#vQzd8-^2ENHNC+<3B~mOC{qw-DdDJFK)K1r5#V<}Uem(#MHRma)?rAFuws1D6%j3@0#r;^>jadK2sZ}J(x@gPYPak|f1e{EYfhr6oyq-XPujHlOK<LGo7B=vwldDGRMR3qDJ*=9PULHi$+E>jrm5aQg;YN7z3#A*tvtki~m>6*j-a?afS({{x&2uL1yxJVEG)7~LG;`y=;4o-0_eCLt8YcF|Yt4C9V3dWhBkXp<HFN;M+4CqK>_=UW(Ld03*~!GzDeQ@gia~<scDYou_oK4ChB9J`hApk4CEuwo#Q<!_o0K>NfO+m#^9cez(=h-3i=DWE0Ch_AfQmi?u}gTee-yfgi+jFmD~g$@+wWwMz#q0#^#p4dCYP5zr&u(Rv7P0A6soly|LsQ$qWi{XE;#z2*4J-Pl$mQr<lh2es}vXf>WIlY#b|FZ5U-+zsh`>Z_E=hZ8GW25CJ-WDWCfJ4iK*Y#lcPeWi3j_{q#J2qNP7YSfxvlXso5x+vuvvm2HqX&W32BSpIQCH=FNBTEyXqSCPujLZVhCHGOZ`V?#yIvID<}O+q^ODddQV;j@0KhdtH|={e@KbvdB6U%jzf;osMDjmLl3>PKwC3#<p$#+|f;Sv8s1FsGfVC7#fas1bo$h@)^J<51DDvmybwO{udRpqc$KqyjMsk5&Qppqw=*8D2hRhV=zfSLQhZ&Y&u_~y38llzd&S02Y9MIj-O1DHnHzBB|jKgno30Gz}#O%Nd?<F{VzDg#Yz_~x>K{r4K5_1hWXz~Y+*+wth*h!?QC@=1ggd?qpjC($Mw!B0HHhUj=U^D!d>2@C*S3nc;&a+;5e}8!-6UBk)&RJfMaDiZuPvVbo}R?QhRs~Kl~G)pf7TiC@7eK_uS04J0V(VL(bD|DBSJoA;PBQ%dkDy{T$>K8;mfTk2Z&37TJ1(+{IHGPSQCP6icALf>RCBui%d|TsK56maw;A>tiV0C;k;Tu=o?{?>MotXQ9iTM4}J0VTb~1vT9%|JE{P6Hd~2c)NqJpmtlRDmQ$)bYt+x6W%nNeCG*V5V_NJCigbTVNM(0LCBP(?)-8T!_It*Cop8KRd8K)rV-lV|2o;w+5$2Dj`Vqhn8mT!qJ-H$I_1_emr$r+d(2WJQf2+aLvN6LXZgx>tq-ZPm>py|BB%uk*j+*Ow*z$K#N`8p@>Qv0~+{247FN!$^@J-o6icc=OyCpk_iZh{<Mk<6dUPIB`Tq+hw9vDZeYRp{~8SBMEXO5u&2Pm6ZQ=%^xO6{q?S1rM3ZAOx9a;trKzKnNa&69j(*L`|2b=0(D^bl_*uX<u4d6_Z-CX#NxC--#j?FOG!pCcyw)!S;7!_ycVEM}HwTl)MsVvXc$DLK+vf4-$W0fE8U84<{ZM}yibkm3V>V^636e84GGdy`6;oX-}+`yn9fC{Qk>{*;Z*oPYWw78Z2qj3@1Frym)(%BOhYSzmLyhm>9vJWL)%x~2822P70#LR*h~s`Dw(Wf_sqb5^EUjyZ<G*1tUs{w@JpU26M|&tdfVkfXqkd{Kd<+^@CS6*X$0fZ8_=ejDdd@p7N9_Gh$}HUe$oJ^}P~1+5`L;Ul$r5gh{;#`ybbYNSqigR3Wgw>$NzH2=`{I6G0kquKFw_RlAs@1LCY@K?wJps~1d5j$Eyl)=1cu4Faqn%H-)W1dEAI*Y}zbR`84e_l9#&&!`;;b$JcY**wH;p3Y7(-;9t$QCts3*QnaX$JaUuo=I}ODTaXhA&OjI_@1%43HIXRN}H?uiL}M72;KRbce#p)6EKrw64pz1C9!~@6_{uDtGCiKv@T?)4kl8W5iuf4Neg4sVhgj+<70SOf3c`QU{ncpb)&u5900*IKn36O8uRjDSxAr5#Bg3ABoub+YRG>;QA`ahFEb=^n{3>wj6(0#>tn8+pW}nHG7V#QnI>!4ZOa9!Ks0?N};fS4Hw9QLN7~`X`kUKjydjeN-idTM5BHh6x|pW0mO(VB>y2Te~jTvhRb<;qT|jYw)Cm?vzX6iPZ3^^OIou;EXLXCEv}Kkn`NpQ`!1yYas^^0+mBKaQEaIZ<GDj$d30}kN?1oAtyLGly<djN)pG0VJ)wMZc*3@%!~ZmHt2yN)@<7<?N1a(fqAox%g3G2;RljkDEL4wLm@%EQpvxa*(>_fT-ZI{d%f_15EG2>{XUxy#5w>tZ168B>l_>+{&J-98B?lwj3GaMq*)??|{mQ42GHEzur_{MIHTgGiYW{>va1lO=_u(x$FA1vH#NfiG9tMTt6DN}~Xmz*BZNy`Hlw<c*qccnP#T3lc_z#dLWwWAYPw4U-kCQQW4C9y5;SIkd2`G4dGy=PG0DBD8-PNN|o!^TzTOEu>%&y^Hi`Z&pk>iCjI0EV2_~E};j9z;h4a=wmtvPfbpC4SPY+BN9Yq}NGMB;Mg4>T|pG(dt<v7OMV&?tp&gHqr#XcG9L*bisodA>{SLsMCnw6fXMR~(vQ;Rp=0sA0%sV{XV*)2IE5=MLwOR8)l=oO{fF7oxoiPcaS0*3i+7#G<Qhv+j=~uZazy&<K~}@RppJ5PcFVZelhd`*m%%OrJ`02@1VMUDWhK#qrNT)Sn3NL!g8^1e&>WRZ>>O`mkRS$zsS+=L(or<u4xa)}W-HP2L;LJ5#MG0uc{Pa-|RSr{HU0+|tBRZ(rW6TBlV&zlBoxe^St?07|G^B)o2jZo(!dQu@v6y6m*kyW?`XQ^o+q2AiC0);m&HCEwjT(H=+XDkOAt(U%85x*d4DD=z=_e3mh^<;XJ}p52f7pN{#T^-=j+$%p#n8AKHWbFs(6BZu>;J=ikrx`>J@QN{G4&I^JZ>=JrT8h9DQxGmfOJfAk(+451u8U6eA5V(5}qqs^1&K=&#tRLW!nMqw6c=)kTd(cgwpaxvELejSOoEO7RdSro{ngvG<|AX~oqTMoTI%EFy;Y`h*s(Wx0(U&Q(S=b{}oGWa~*ld)7oO#A~?2Q~9Xl=$3<3nJpd0`@y$N5@}GnCxG9-vSbc2RiNHSL4;g?;k?9*NvekmS;xJ<XXu1+0m%pWc@}&Xd~wO+So{CTQV5$$(`1Rc60JAQ%{8OG&yjlL<0^#rTFTX@r}=$wn}>FM;AObRhLSf}f(G;XEv2nsNuQ#<yrw;IhuAXP<+-f)mw0S>VrgYjy^xGkFyaHZYY`MT@Rpe)5h-;D5L~HmcV72oRk4xFY?@Xd4n~aafEgxsVzryd<EHRqgWnk`|FQ7TrGVva~yphNy^GHcIs~=}&7tw>L`=yXP;oyv)TwW5KefQW<n0n}3dvM1pFs*AYm8+6UhAdE&OvLzr0Hyec_aSyT%R3n90eMvv!36kYHnUpyKxLwl(};mFs@#fd+#3}5X%qcprBzBI9D{Y^Hx5>lly+-l=8+z}9rVCO*_2izr3c$z*Y3#U+AAU6npXrqh#3fBMtFN>&p-fDDT00Hn8^QZv;HY>zqvBYQl0ssI200dcD')))}
  tree_table = {206: [0, 0, 1, 2, 3, 5, 5, 6], 207: [0, 0, 1, 2, 3, 5, 6, 6], 261: [0, 1, 1, 2, 3, 4, 6, 7], 255: [0, 0, 1, 3, 3, 4, 6, 7], 256: [0, 0, 1, 3, 4, 4, 5, 7], 257: [0, 0, 1, 3, 4, 5, 5, 6], 258: [0, 0, 1, 3, 4, 5, 6, 6], 253: [0, 0, 1, 1, 3, 5, 6, 7], 254: [0, 0, 1, 2, 3, 5, 6, 7], 279: [0, 1, 1, 2, 4, 5, 6, 7], 283: [0, 1, 2, 3, 4, 5, 5, 6], 284: [0, 1, 2, 3, 4, 5, 6, 6], 285: [0, 1, 2, 3, 4, 5, 6, 7], 278: [0, 0, 1, 3, 4, 5, 6, 7]}
  factories = {
    '278base':[('moment_base',make_moment_base_278base), ('basis',make_basis_278base), ('rules',make_rules_278base), ('mixed_rays',make_mixed_rays_278base), ('ranges',make_ranges_278base)],
    'last':[('moment_base',make_moment_base_last), ('basis',make_basis_last), ('interval_ranges',make_interval_ranges_last), ('interval_cuts',make_interval_cuts_last), ('check',make_check_last), ('boxcuts',make_boxcuts_last), ('rules',make_rules_278base), ('ranges',make_ranges_278base), ('identity_rows',make_identity_rows_last), ('cap',make_cap_last), ('mixed_rays',make_mixed_rays_278base)],
    'easy':[('signed_wall_rows',make_signed_wall_rows_easy), ('moment_base',make_moment_base_easy), ('basis',make_basis_easy), ('both_ends',make_both_ends_easy), ('rules',make_rules_278base), ('pyramid4',make_pyramid4_easy), ('ranges',make_ranges_easy), ('product_rows',make_product_rows_easy), ('pair_rays',make_pair_rays_easy), ('range_proof',make_interval_ranges_last), ('range_cuts',make_range_cuts_easy), ('check',make_check_last), ('mixed_rays',make_mixed_rays_278base)],
    'weighted':[('moment_base',make_moment_base_weighted), ('basis',make_basis_weighted), ('pair_rays',make_pair_rays_easy), ('mixed_rays',make_mixed_rays_278base), ('rules',make_rules_278base), ('pyramid4',make_pyramid4_weighted), ('ranges',make_ranges_easy)],
    'height':[('moment_base',make_moment_base_height), ('basis',make_basis_height), ('angle_bound',make_angle_bound_height), ('envelope',make_envelope_height), ('rules',make_rules_278base), ('pyramid4',make_pyramid4_height), ('ranges',make_ranges_easy), ('adaptive_rows',make_adaptive_rows_height), ('phase_caps',make_phase_caps_height), ('mixed_rays',make_mixed_rays_278base)],
    'legacy':[('moment_base',make_moment_base_legacy), ('basis',make_basis_legacy), ('mixed_rays',make_mixed_rays_278base), ('rules',make_rules_278base), ('pyramid4',make_pyramid4_height), ('ranges',make_ranges_easy)],
    'j8':[('moment_base',make_moment_base_j8), ('basis',make_basis_j8), ('pair_rays',make_pair_rays_easy), ('mixed_rays',make_mixed_rays_278base), ('rules',make_rules_278base), ('pyramid4',make_pyramid4_j8), ('ranges',make_ranges_easy)],
    '279':[('moment_base',make_moment_base_279), ('continuous_cones',make_continuous_cones_279), ('basis',make_basis_279), ('cubic',make_cubic_279), ('mixed_rays',make_mixed_rays_278base), ('rules',make_rules_278base), ('ranges',make_ranges_278base)],
    '283':[('moment_base',make_moment_base_279), ('basis',make_basis_283), ('rules',make_rules_278base), ('mixed_rays',make_mixed_rays_278base), ('ranges',make_ranges_283)],
    '284':[('moment_base',make_moment_base_279), ('basis',make_basis_284), ('rules',make_rules_278base), ('mixed_rays',make_mixed_rays_278base), ('ranges',make_ranges_278base)],
    '285':[('moment_base',make_moment_base_285), ('basis',make_basis_285), ('rules',make_rules_278base), ('mixed_rays',make_mixed_rays_278base), ('ranges',make_ranges_283)],
  }
  records = [
    ('easy',206,'compact-6',6,{},8863),
    ('easy',206,'compact-7',7,{},8628),
    ('easy',206,'compact-8',8,{},8897),
    ('easy',207,'compact-6',6,{},27294),
    ('easy',207,'compact-8',8,{},26893),
    ('easy',261,'compact-7',7,{},14637),
    ('easy',261,'compact-8',8,{},16398),
    ('weighted',255,'6',6,{'tree': 255},19045),
    ('weighted',255,'7',7,{'tree': 255, 'cut4': [[2, 1, 1, 2, 0], [8, 1, 1, 2, 0], [8, 0, 2, 5, 0], [7, 0, 3, 8, 0], [0, 0, -1, 3, 1]]},30132),
    ('weighted',255,'8',8,{'tree': 255},18808),
    ('weighted',256,'5',5,{'tree': 256},18533),
    ('weighted',256,'6',6,{'tree': 256},20630),
    ('weighted',256,'7',7,{'tree': 256, 'cut4': [[8, 1, 5, 12, 0], [8, 0, 5, 12, 0], [2, 1, 5, 12, 0], [7, 0, 3, 8, 0], [0, 0, -1, 3, 1]]},32166),
    ('weighted',256,'8',8,{'tree': 256},20079),
    ('weighted',257,'5',5,{'tree': 257},25482),
    ('weighted',257,'6',6,{'tree': 257, 'pair': True, 'cut4': [[2, 1, 1, 1, 2], [2, 1, 5, 12, 0], [6, 0, 1, 1, 2], [7, 0, 1, 1, 2], [7, 1, 5, 6, 2], [8, 0, 1, 1, 2], [8, 0, 1, 2, 0], [8, 1, 1, 1, 2], [8, 1, 1, 2, 0]]},29726),
    ('weighted',257,'7',7,{'tree': 257, 'cut4': [[2, 1, 1, 1, 2], [2, 1, 2, 5, 0], [6, 0, 1, 1, 2], [7, 0, 1, 1, 2], [7, 0, 5, 12, 0], [7, 1, 11, 12, 2], [8, 0, 1, 1, 2], [8, 0, 1, 2, 0], [8, 1, 1, 1, 2], [8, 1, 1, 2, 0]]},29991),
    ('weighted',257,'8',8,{'tree': 257},18922),
    ('weighted',258,'5',5,{'tree': 258, 'pair': True, 'cut4': [[2, 1, 1, 1, 2], [2, 1, 5, 12, 0], [5, 0, 1, 1, 2], [6, 0, 1, 1, 2], [7, 0, 1, 1, 2], [7, 1, 1, 1, 2], [7, 1, 5, 12, 0], [8, 0, 1, 1, 2], [8, 1, 1, 1, 2], [8, 1, 5, 12, 0]]},29587),
    ('weighted',258,'6',6,{'tree': 258, 'pair': True, 'cut4': [[2, 1, 1, 1, 2], [2, 1, 1, 2, 0], [5, 0, 3, 4, 2], [6, 0, 1, 1, 2], [7, 0, 1, 1, 2], [7, 1, 1, 1, 2], [8, 0, 1, 1, 2], [8, 1, 1, 1, 2]]},44430),
    ('weighted',258,'8',8,{'tree': 258, 'pair': True, 'cut4': [[2, 0, 4, 5, 2], [2, 1, 1, 1, 2], [2, 1, 1, 2, 0], [5, 0, 4, 5, 2], [6, 0, 11, 12, 2], [7, 0, 1, 1, 2], [7, 1, 1, 1, 2], [7, 1, 5, 12, 0], [8, 0, 1, 1, 2], [8, 0, 1, 3, 0], [8, 1, 11, 12, 2]]},37517),
    ('legacy',253,'6',6,{'tree': 253},19716),
    ('height',253,'7',7,{'tree': 253},16999),
    ('legacy',253,'8',8,{'tree': 253},12795),
    ('height',254,'4,8,7',7,{'tree': 254, 'capped': [[0, [2, 5, 0, 0, 0, 0, 0, 0, 0], [4, 8, 7]]]},20691),
    ('height',254,'6',6,{'tree': 254},5394),
    ('height',254,'7,8,4',7,{'tree': 254, 'capped': [[0, [2, 5, 0, 0, 0, 0, 0, 0, 0], [7, 8, 4]]]},24129),
    ('height',254,'7,8,6',7,{'tree': 254, 'capped': [[0, [2, 5, 0, 0, 0, 0, 0, 0, 0], [7, 8, 6]]]},21142),
    ('j8',254,'8',8,{'tree': 254, 'pair': True, 'cut4': [[0, 1, -1, 3, 3], [0, 1, 1, 1, 2], [0, 1, 3, 3, 3], [0, 2, -1, 3, 3], [0, 2, 1, 1, 2], [0, 2, 3, 3, 3], [1, 0, -1, 3, 3], [1, 0, 1, 1, 2], [1, 0, 3, 3, 3], [1, 2, -1, 3, 3], [1, 2, 1, 1, 2], [1, 2, 3, 3, 3], [2, 0, -1, 3, 3], [2, 0, 1, 1, 2], [2, 0, 3, 3, 3], [2, 1, -1, 3, 3], [2, 1, 1, 1, 2], [2, 1, 3, 3, 3], [3, 0, 1, 1, 2], [3, 1, 1, 1, 2], [3, 2, 1, 1, 2], [4, 0, 1, 1, 2], [4, 0, 1, 2, 4], [4, 0, 5, 12, 0], [4, 1, 1, 1, 2], [4, 1, 3, 8, 0], [4, 2, 1, 1, 2], [5, 0, 1, 1, 2], [5, 1, 1, 1, 2], [5, 2, 1, 1, 2], [6, 0, 1, 1, 2], [6, 0, 3, 4, 2], [6, 1, 1, 1, 2], [6, 2, 1, 1, 2], [7, 0, 1, 1, 2], [7, 0, 5, 6, 2], [7, 1, 1, 1, 2], [7, 2, 1, 1, 2], [8, 0, 1, 1, 2], [8, 0, 1, 2, 4], [8, 0, 5, 12, 0], [8, 1, 1, 1, 2], [8, 1, 5, 12, 0], [8, 2, 1, 1, 2]]},74578),
    ('279',279,'5',5,{},2789),
    ('279',279,'6',6,{},23240),
    ('279',279,'7',7,{},18527),
    ('279',279,'8',8,{},22462),
    ('283',283,'4',4,{},2837),
    ('283',283,'5',5,{},6377),
    ('283',283,'6',6,{},8588),
    ('283',283,'7',7,{},7063),
    ('284',284,'4',4,{},31262),
    ('284',284,'5',5,{},34209),
    ('284',284,'6',6,{},24738),
    ('284',284,'7',7,{},37598),
    ('285',285,'4',4,{},4137),
    ('285',285,'5',5,{},19292),
    ('285',285,'6',6,{},31065),
    ('285',285,'7',7,{},22789),
    ('278base',278,'5',5,{'tree': 278},19509),
    ('last',278,'6',6,{'tree': 278, 'box': [507, 1376, 869, 621, 1506, 1490, 1581, 983, 1701, 349, 1725, 845, 821, 193, 1714, 169, 1570, 145, 903, 1352, 1304, 637, 1690, 121, 1328, 797, 832, 999], 'ranges': [137, 159, 158, 154, 131, 160, 127, 157, 132, 505, 162, 139, 163, 147, 499, 161, 183, 133, 523, 164, 507, 443, 547, 428, 156, 433, 22], 'idcuts': [[1, [0, 1, 2, 5, 6, 7, 8], [2]], [2, [2], [0]], [1, [0, 1, 2, 4, 5, 6, 7, 8], [2]], [1, [1, 2, 4, 5, 6, 7, 8], [2]], [1, [0, 1, 2, 3, 5, 6, 7, 8], [2]]]},74259),
    ('easy',278,'7',7,{'tree': 278, 'pair': True, 'both': True, 'cut4': [[0, 1, 1, 1, 10], [0, 1, 1, 1, 11], [0, 1, 2, 1, 11], [0, 2, 1, 1, 10], [0, 2, 2, 1, 11], [1, 0, 0, 1, 11], [1, 0, 1, 1, 10], [1, 0, 2, 1, 11], [1, 2, 1, 1, 10], [1, 2, 2, 1, 11], [2, 0, -1, 3, 1], [2, 0, -1, 3, 3], [2, 0, 0, 1, 11], [2, 0, 1, 1, 8], [2, 0, 1, 1, 10], [2, 0, 1, 1, 11], [2, 0, 1, 1, 12], [2, 1, -1, 3, 1], [2, 1, 1, 1, 3], [2, 1, 1, 1, 7], [2, 1, 1, 1, 10], [2, 1, 1, 1, 11], [2, 1, 1, 4, 9], [2, 1, 2, 3, 8], [2, 1, 2, 3, 12], [2, 1, 4, 5, 2], [2, 1, 289, 1, 6], [2, 2, -1, 3, 1], [2, 2, -1, 3, 3], [3, 0, 0, 1, 11], [3, 0, 1, 1, 10], [3, 0, 1, 1, 11], [3, 0, 2, 1, 11], [3, 1, 1, 1, 10], [3, 1, 1, 1, 11], [3, 1, 2, 1, 11], [3, 2, 1, 1, 10], [3, 2, 2, 1, 11], [4, 0, 0, 1, 11], [4, 0, 1, 1, 10], [4, 0, 1, 1, 11], [4, 0, 2, 1, 11], [4, 1, 1, 1, 10], [4, 1, 1, 1, 11], [4, 1, 2, 1, 11], [4, 2, 1, 1, 10], [4, 2, 2, 1, 11], [5, 0, 0, 1, 11], [5, 0, 1, 1, 10], [5, 0, 1, 1, 11], [5, 0, 2, 1, 11], [5, 1, 1, 1, 10], [5, 1, 1, 1, 11], [5, 1, 2, 1, 11], [5, 2, 1, 1, 10], [5, 2, 2, 1, 11], [6, 0, 0, 1, 11], [6, 0, 1, 1, 10], [6, 0, 1, 1, 11], [6, 0, 1, 4, 9], [6, 0, 2, 1, 11], [6, 0, 4, 5, 2], [6, 0, 208, 1, 6], [6, 1, 1, 1, 10], [6, 1, 1, 1, 11], [6, 1, 2, 1, 11], [6, 2, 1, 1, 10], [6, 2, 2, 1, 11], [7, 0, 0, 1, 11], [7, 0, 1, 1, 10], [7, 0, 1, 1, 11], [7, 0, 1, 2, 8], [7, 0, 1, 2, 12], [7, 0, 1, 4, 9], [7, 0, 2, 1, 5], [7, 0, 2, 1, 11], [7, 0, 11, 12, 2], [7, 0, 317, 1, 6], [7, 1, 1, 1, 8], [7, 1, 1, 1, 10], [7, 1, 1, 1, 11], [7, 1, 1, 1, 12], [7, 1, 1, 4, 9], [7, 1, 2, 1, 11], [7, 1, 3, 4, 2], [7, 1, 299, 1, 6], [7, 2, 1, 1, 10], [7, 2, 1, 4, 9], [7, 2, 2, 1, 5], [7, 2, 2, 1, 11], [7, 2, 2, 1, 12], [7, 2, 11, 12, 2], [7, 2, 308, 1, 6], [8, 0, 0, 1, 11], [8, 0, 1, 1, 2], [8, 0, 1, 1, 5], [8, 0, 1, 1, 10], [8, 0, 1, 1, 11], [8, 0, 1, 1, 12], [8, 0, 1, 4, 9], [8, 0, 2, 1, 11], [8, 0, 2, 3, 8], [8, 0, 2, 5, 0], [8, 0, 316, 1, 6], [8, 1, 1, 1, 2], [8, 1, 1, 1, 5], [8, 1, 1, 1, 10], [8, 1, 1, 1, 11], [8, 1, 1, 1, 12], [8, 1, 1, 2, 4], [8, 1, 1, 4, 9], [8, 1, 2, 1, 11], [8, 1, 5, 12, 0], [8, 1, 316, 1, 6], [8, 2, 1, 1, 10], [8, 2, 2, 1, 11], [8, 2, 2, 1, 12]], 'signedblocks': [2, 5, 6, 7, 8]},105421),
    ('last',278,'8',8,{'tree': 278},26672),
  ]
  numeric_columns=(
    b'{Wp48S^xk9=GL@E0stWa761SMbT8$j?8)Ho{#^iECjp2RAp@!bk{egFR2?+hFMP~ow+V`CU4#iSAC5^oDo)u?!w<DC(Q|0gLESAnq#0>+b;Li8kIwBxWCZ8CUp8QPBM|Aj{L};~&$m`sTU2d)njfI<6Ky{rYGkt*KT!4rCjnVn1K8#OT@C(!7bn3U(vjO04$!$yX@T5|6EjQrBx=gKiFIzqwJaWZiq>j~K~Uv}6TxmKsTr=j-bBKP__PvVLS8fzKp0uO$*QnGk7`*ES3ep$ke2X{<h)}qH<f3kM^D=XZV}qrXe~|K0;BNq4zXs5W}*RT_%bk8C>^?z^MvU8qZIZ~rSqVVbc<ZbKm-Z^RsxqX8)C)5;~q*-Ms7%Lu#v`&laJ$B0W$QlA!mFh7iXl_Aak=1Gr!l)8<mG~b2GSDpAP8Cv*&PYu%7inzy$s$Bj;%|VwLp%o}!#MvfETK!G>TV6;<4B_~oDzU|SxB`f&S)KdEC_szRUmo)$|=<KO3E2QgA>VYz3TMQ@caK@keI;Tc=?@i_e-CHsnhVbCP|U%}G>E-9tmo3l*HBIJ+73C1LqW9=;s6fsSlrZ$&><oi*lpqlkG<xS(&*YT>lK1DM_PdAwnxxDH<eJ&5(SVG$ey4L|&Z>Ifz7O#rmVI{whDkAqdLxh<6_P=+rYdZ!EN}l<aJI@BzrtYezSVZfCquh9#uJ<k>Bi&If>C$2tu~vJ;@$`OoOLYi$9j^F1R$k3?tz~D-UC3M6oWqaONhjmnaSEzUzB&72d8<IMQxQk-CUHhuA+<w)0Nd**N(1SWOW+ZO^!d?A-6w&E{&$0?#X2B(=zlO&4C=1Uq9%r$bV_;<*z`R;65(YaxW~Ajj?yG?>s;RaT;;{m>>5O1?p}Z*#SPg+Bqo}SY{2*gamoNA4P4i(Z4Oh7KpBqW2MYkUcgmTrv4l_=U&-|Ff6o~bg&R$f-CVN|_vFM6R7pJ=220e~#ymZR@tFw?6n_ZpLsf5Rj?LEPoF9Zx$I)*V+FU7>lqu=}*bUnb0jhSCq!HzXqOtrdpX8_5RijTy3NirB2{D~wc^@&Q&d?0*e8t@QZ{6X&9ot91ZtOE@($$+@P$!Js)Y&UXCq|b5{LAjW(d}$dpnpEaZK4J@c|-sDmoK32r$hnJCyCM;N!z3Eow3~3Jo>kAM?Ka6_Y!wl)Ss8Zf&EHan%#D-%G$DG`m;Ey`{iMu+8XXVVOXDjcty*w&SLdpEEA5d>mK3o@^KIwG`6K^PW@L)*cEGPPX3Qeazk@PSqWPhw;;Axl<ms?AL|U{|DRTpDb{~Tw2&o2k<{XLu;tOBDjeNv7O)>@A5$2Td3p)v<=_lo8b)t3R<S~k+^VA$=99N~orq~9LYXH76b{dhN7q58S)gPZ<s?gsR&+Ikp5)7eM=}$$i(eoCS&YW!B<jviU|Kg_dtzD`A$O`Hx}L+%PwP7p=ln2uk5|`Ko3)ZJLl7f;-4&6i3!d&34@eq^pZ{m$!wjp8aT%ks!ePYo47B%V1ckH4V(9;PQrxa?Ul*I1@CzUobLACws`zpE6Il&n*r%LhRuB`o7UlAP^umDia#i#H7`72;On=(fC;E2j*A{40x=d=4h;<ihsQQVLHBy1Bv^c367Kll$exrk+7|dekNUxE-VcwMPj$mHBlXO&;cw<a*mPP-^<FF;U_Xx5S%D_1Ou-7*DIvxb8dDE0l)R6Q<%|43ZSwl9Jd-*@Tp|*RQosp2$(X-WFIpoJ#Pi%q>kQW&klMtB~7+*X#Z&JE!`Gn!@!$^5fH526g&l;U*CgUef!3Z?gxrq%Hc;za=mbYmV2896N1MbKMk2C*&khH7|Kb`iox|e>pm`)^%M@ah|cn8tD*echHhc+6z*NGP5a%Y+%eXj#EA;NSuv1kw2RTW#T&795&8PH0buU@L~$(QRw34Mg4)zULN`L?Xd{NPQ0t_d!&U^j;%SX}Z-@9|N9II^5>=>77b#CVbjDedJ6mU4xL#q48Y&KBMe=zv{9+-e4e<LB@W1Q_Lk(w9iuNAl%Nunv4tO|k+XUk5GXR0$GAMSiZKnL+{5rGNqgL2=5($}*o=i0$r(@!e'
    b'zNN)KaZI5&3e0rA2c)*)-V{BPR%CW(++wWp*5?lYK}4lZl_sB3WorvOh@oUh42_Nw<IPcu%@1=>Afb1kx7uB|Xo4&4UJq$HOB^en9)*^Gp5g~6MxwdG|wo<k=X9pfE65rK+FUC1uDwnhh2a+K~sxQ#l&N)&)wNF8TucSH0e2X<YYv8HN-s5dcK5Mq599*x2=F?K-3YMs6gi>b!6PQs%mL?-Y9^!bFDX^A{n9;(JXipnkw+Lua2`!Y3reZPW!YP*nG%RS}|cu}S)38Mq#7;QdMACfg?806&0#AJ<ee+cU~aMgS^I9M`v=!T-Ch?Sp-Dk8b+0B>j~B!?Wl!_JXR1hfaiqGKOb`M^!Ut22RqFDe93A!0pXL>&!HjHCZOw*8yfxH9T-QZ3j<%IiY#2L$RStJpHFkN`WBTeJLu&}<ApWx{q3f7HI`TU`_C#Gsq<sL&2;bpd@;8IWn&&h^JN3WgKzZLJSD71iAr0M&ramEooyqKzA*Md$ysA`dJnmO6rc6Sv)mTgyux%yj`wC~E3P{U4x4V%+DXqsW3Ck0RHR^eFy~T~2$Ha%){PnCQw1+*$CKdIoKs^`=+f)fvyQDm7Jt)2gVdY~?br6c;Th0m^9S<+nwKMRxMHROK4{xQrf7J*JVw!cNGD+`B}OJKN|!+QEop=<W%mo~Q_xxk^qrYd55CCBEJ>OE~U~J!_wfJ`*gA3l{*qXwqZ6{SjltA6+r%v9B{K?8(E{HX14ZjD&{S_mNA<IQ{<MrB5XoNQBx(G5}AwwuK35V4o#jzO$uea?)1fQ?(QrzsLIe55_}-yfP~LN!gPUOR3&OMxRDCk(i%6WFG&p0E2*I2VBdal9PyhBYRL8<ebBu$KkfBFR&9|-ZV4dbEBVfz}-&|2WtC@{HM3?bGlmF7N}H8-9QB1JB1wM7ZL18t+Ok}(I+T{6c||e3iOKnjv}x0?02&;koM2g9K!)H15EC>>@`(^p!gHIqo?l}rTkcZB?;!fq=ruKvxgNt2~7+HIUfjrG{u=TyctG1rQx#DX97&aleSKZv(RCD6;<x#c<~|1ybM@E%;KI*R%;(Dwc9w0zg7_C##m15-$YjgYHtP^3|+bmdkax#g3UbKPxaXefK-d<ZNn8KHZXS316ZO>8emwp?df%CA_j|>_#QxG(=A$u&i!cNtV^{1^KkxeoolfL@;&IOw5uTHo3u4X!_qb8d>Vs2@_~UQY&q4X`MBwCB&JQ=PI;MV8n8f*?p0?YLJ{sIA=963;m!_Vjiu-YB7U`7F^~jBzD5v#V0=JD&j8eeg1$r2Xa>`T?3#nD^bcKTfK8HH@!<&!mxG5Q<!;^)p6i`RJhH5Kjrv-pMZp!9-D&wCLC3S-RSD2x6V>GK`Vrs%ov30X5L%SDT#I<XTyZgsf*ov}f1Wk~s2M3qe<;-J=!X@lRpQEgLM7pFIUZzWE3IuFF78t@v(C2EnDfz~<Vt<YpO^!hBvsTe$xzVWksKBykS3S2Q^6Yuc=x3tLpS3d<TVM+K?QvhtUZMbj&a%}q}2O4cihwRl2Y{`gZYr#&pQD)aPn}C6Mc+U5|OmFK^aqcuJ=G`5r?dyB!sOs>J`fkxFMIlRlmyqBwChZSxH{Iwe>6GytA(CXK6dAi{YE$<+^G0V-f45S_XGnRf=-BBn%@NLPl+6XRHQ!l2K1R?-5jb&Uc($C^I0aEW@VQ;H|0&UPBa-fIGnJq0?{~Pe2UKehh-tOODgV)T!iqYHspe4<$$<@}!j8^zTnNz_VRJ>Ve+jFKLu?1;MR<B|h9E$%_{KI2Z&dF_{gVp@_i}{&v8%r)U3u4&M}7G-|?WRo(0iIB~4%%DWK948vDtsVFR2jNmt~1FBkUae4|jY0itJ0e^V`TDU(y=tA%9y;Pyn7Q2JA%t{9vXJh8%g-6Ifj976%&nx{`Bzi{POzB$lR_UHeA^yqV@EM(iO%zV25G7mZPWNww#7(C;1pk#Qqp!gnw&f&N&;5XAy-y2>IIlJOR-2pY5~>errHhxjP+jelypTI09<xA+_PJ7~a5~7x>|a(<4fRLhO2w9F_?`a8K69F;dDG{AgnwZ|l2`Ff4^H4iT'
    b'SX}yApT!uDtM6+fiG}W5QbY5)dZnb!P}V$I0Cqa(dLy_XI+`6V@%lKB9%{bvm5i%vx7jm)UuI17C7)ypHud_<iP_dl%gROdDg>trPki9L~5Y=g%!n4UU3<7*Mx68V-TZd4~U_lITobn3k8n5EP`^s5&Jh3y6Qve*Dx2*@fj3#8VX-m;=%cUF^rYVaFt(3oP$j0enumH;@5|Ef8Ps@XohQ=kBv1V`ad^rwwnx~1&NDfY3x`qR7y!7xkQu;-|jlTAzCq?D%XO+@ppqrDY;^qMaV<vd^2;FBQH+@k2@~!z2K8^^L+?-JZrBlu<D^96$)>oP&YP0eQ4s%<ZqF7tLUlX=)WBI>c}pe&xu9j(h+ahRp*ti-1W%&sL1r`X4Q$%e|ctclQTKvv7>Y$C@*3)26Bc5ZRmkjI*grma)QYiFpTeX1C6HFpdO0=r|ADXQUDt5QlIuo+x^Xn=lM?wzOk|dQI<hn*KYA7L|>ocLRO#=$33+uY_I1u2$;4JG$e&f)NC(!HyU?E(0i*P3l-A7xz%bYumE^Rx8S=xQg^Nk+shauXa5|KSy?l_M*gp_H>h5{%nrTUg|#r>L2-DeI^sWZ1pA1*VZUV}t#GpG2ehDH{iytv3i1Zu!fPEYdMDLFgp)Wc?K!j;#uK+m<A`Ovtze<<P((#%hvrc22pq}FN)y(F)PndFRXnRQ)5|UlA(9VJJ0ppgU0ODP)6pr|!heJH93s~UnGV930}uB{C?s9;D}Mr1MBNI=yqM5o09Tt+C^R*=P>Z@|l)~@*6#D?d&f673FkBl5v~n1w!Jj{h6#?j<1HiyrizZ;PN9Bdd9M^4C37<Q8w749I#G5Pe^9U}!3t)c4pVj(udsxI;21OOj`xb7$F_#bsAs~Tp<N<4fH0ghHZ>hJJF%Qlf#sy2>*h0F_I3*Y(0f#_|o7}O25zObjC<HH8brJYOC-;|jaAmHI<yOD2P_>`WUAE;0z1|^-wRX<IElV2akD+U7b|a)=FGJ2Dwkfs>pD*BE&XDMMFV~{?GcA99EgiD4&*Lo>OhP5%xa%6VL}Tn1&tHrpkQ)&?$w|O{33BD0^4wQ2i6sybh18^h4i*4&Kk1+dV|fHC-*7RZ{z4wJoU5dPibIMUwd|+l_<dTL9--LTsCRGkPSwPd3Aa>&ie*tg@F$|$nYaMH4I~+0qVj&Pe{ec@-F@0MCl0h0E~O?=%(=n3)_`(YD&!;VJW~c%YrE(%d~`Us{airtE&a3yxTGhUPFn9$H<)rNqO)smeK4jYb6w8?ZwnKQzJVCHQPQN~pXTTE`dPF2Ysi}^nXLr&$)JX_p{<m@_-{BoMitVbOs%GFk7Ay8y6DHeJCR*0jeTFxXNTXqS>UCyxM<*5zR|EgZKDXrlVyJ$-6McO<=|IMY>x9YYM_go(`F1UG4h2FMgTw1*q%nWf@me=u31mDPaf8<e<qb$CE3Wr+V`taQ5Wl~2oU>&P0*d`td=QRgs%$3r0dMjmYvp6(d9L!tF77>Q+^n;6p((jY)3Q6IarO4vcDVwu<#N5lnT*3e;N*ep~~3RtJ#AS8uGXBB}toL+1%M+;kp!Jug}$)KNfBJM<t3%J#Z)JS6G0uCQ};(>RpK%TGlX>r^H9Y{3Q=<71C^Z(FV3@NvHVv-zhH>MiK`?el?%4Z|%-#wXzo<RXBydkJwaYhZb4xYD84X#Y~pj818WOTq^`1vPFs}U`gThznk;8%A#~p*&7sjf?$h}mgxsPBdnPL6E+;ZLWFUU%dWDLl#iRK=Nj!L<bMk$>GYF>dmed0y7$!scb8_R5P}b6wH3C8MMhMYW_%2wD%<(QF_=6Xq;rmdaru>`&1@AjDc@3P4DLBD4-ZwOOjkGU8VeJ3YlC<o&VY^Y5hcW<wv6m}-pn>%5?5YMr)3bKR~FD{RSL@%XGAb-p4?CDzSK5docsNpjOM&nI|F@=a#$f>Ft`4NDX5FkYxP!rWrhTR^s*rE)&byUNY%)>LZz~sYtaOnXKENyn-%MqNJj<BbmbB^eh{N%r(G4~sQq{bp(f+LVpa-UP5%fbJ@5l$<LWL&HOaN_i@|9rpw9kMS_fkG&QxAb^<u$'
    b'Vj?+kk=95-x89Ou~sb*ueJ3YgNjDNmrFIO9Vi9XjGjcR4VkJA-ZIB825xVwopt}in!tvjfuizZuM$A@0*u8YX`kq%H_+Rj1Wa_0L>Kvc$g1?E{}5{DG$lhG-jWz&$uDVyF$ow|5{Z=!dc{;Tye-c?@3Z(Wj)<R4{8a_sbz5gra|t)b;w*|CviYH$2U14U_OgKLr+ywC7&)h`~C1-7p$2~S;3<Yr%i>LYw5!{v_QZL9gLTwFD>{avQ-l>h)Ia2z)6T}c<v%*1cY8)$ytffAHnI`LIT-t^Z9#L`w&R%$vYd0S&}TD?fpCi7l}Nx@QHQzRg=+VdOWJdHmhF|d*AiiLNO%jw!?sW=pjC0@E@hwT>OFn_)e9w9Law<#Hj{(QsZet@mEYAND3YWpYh^oD5X?k`P}{cMf|Calz`E>r*ScjUlaL(SQM&R^d8ZEy1kx9isU^XJ{$5AP)s*E9`qG|Ym9_p8F`-`;=YGcz&Mn$LuD+{z<n?Yb4%q!@!H2z@=%aqhDQs>iG=lV!MS?*ELEkrz2Q+E=z0mZ#MX;Oh$%Oh;Ztpd9W?ZdLqf+pt?(4)XlV?7MuQSj_(r%Hg1)>INdsYoZwZdwYzbgEGtrY{Xi>7lTsf?!t1qIOB8bT~SDJ#beue{5(Q9!b%1k1sd(HKn3?=V)K+^v9hmb0l#geZ*Aw>VVQvsNlipk7@Hk_(9a=Y4ul>F_^lKTcJ}%RD6}}sC?B4h-!9ny=K0W)4^WyX-wr*nTMcNJWid!9Z$@g=)5xadDdN@});#ZY9aCg#aq@ZfS=G9QlR|CT5NN0<Bw*$wm_@$&*i()<2VvB8#pBr4*1C4+Ob*hvBgIxXRe&DvMNR=dW?lTQhJ;DUTERtM$Cj`Gm;%WE^g6Omho1)o7Rsx31A7VgPFgggqC3O!U7c>wEN8QNhif1poK3yEuo!m+p(aY=@omD4t;AZ6x<dC(HG5X?`h*e9*Cd3gyDGdWBRsK-m<1z*Ioh8(DAg%D?QJwzOh*e+ZVyGGUYWZ<BUV$ayl^i3hH<0Ig8X1VviqHbB`c8UnJYe{CQMJ%16d#6WS?P%g_SgR=)0qtA3@9!y(WFjiIR;g*Txjjw}s=Qc#H15w`^~wH3m7?-dJU%8N3ux47O_1MHf^83!@Jfzx4C=5q`@N;gEeqli|~jOY8IMr|SowWR1~r%<WfU-ENI&5SOfmS*GXTpzO^S$}rlp?Wrh92BSl6sP}7+)T^{XvAtfHk>)!u4_(r+_Usv%V?U!o0Kj$Giasgdxz7B<$Nj}zTV2{fv_)s)H*Wno<(mf$__W?1mUI2*XjJo>{(9gcg?1$7t#HZf9Jp~EEq3nDcnhYxN<$4TmQ3!M=#7S#T80P!0$eZ^(ukM$GVKCvW4i6=kJ5Rt{BmhbwjEA$p&^7tP8yqML*)H|9RD3mk`gJ(T1NXzB}8H3t1`%@Ktt_&iS<H0PiMnfn0fUrNt5gSX>a3V)*#m_<((81KR8YSH+R=`XMjj6=PvZe4U>B_&C}np*@3Kw1KXu>Ogn59xFJ1_jYtX&2Bpl@w^-W`OD$4C*XQ442-4PH{M@OH+~V~@p6MV9SLZr`NO38X{9Tdd5tx=8VN+D>w+=+HDH}7o9FXo=P>)XHs|a7<(%il<I2`pjf40EFmjk3)3%w$;ri{tO7m6%mDF2~Hz%G#8Wc|VLffwG%5ma(|odrHNRnNtffU#WsOGKqmn!2ys$>{1%PU!5<Jc0&8`hx}Gy|0@&Y^xBUn-_OI5cI{6Xh_9mxjMhlW1`Cd8i!EU842~Mdy>#{!~AFiD~U`J_i^crWdXBA(=)E6=4F?bq7UasNPX+`(j;0{ZM`qo!$KEx1%R;M<!3N8I68qn`r9U8-3AZidlai|R`bJ_RW8{9jzH!F+c*k43LL>;Du68rih*2W4s5uDGO7Xq(BvM6oC@c${`2RUamR?dbDyxNO?Ne$Hiaz{@@YheR2qD}V16?UHW*F60pa+AsJfm?oHNLnR1WLFe3y`tGIqiLir@Y-`=)nq6eNfBFdMru4TdrTgZ{^&Anp5Y9edUOSE|+|*_93}{stT5#><pZ7Nneqc8jb{lP'
    b'9a^UIhU;Z|)4Nr$cB$sm?bnl-<q?E{Nt5NkDW+3Edpq0>v+y`ig1=1$RP2u$v3bKQ;CK&AyPXxFCq|Da)w#qG=MRkg`*JChhdo5n4t#{3_jhBm*36iRHwty3Ub5SRvg!6oh}!0yM*9LC-HvXpL!2&gl_5?is+ohR7_F27b{GB|JvjY8+2>6hb)b;2h(G^sD|oK)VYihfZ~!e^giHPnGf+urAo7l+HRy7cWGEw-?2>N`I+j4;sxRgr-Xt!fUl32Q?YUT|B%{CmpN+va;06k*FXg_v|rQ3SR~CD<^o)wg|uZF~^piLSlQ6Z5BEe<McF%8U9wl9O5EDDS$CZ1u`A48G_b8FEVuq=;lqT#}>xov!q5RnC9nYeGy!Ci^&hVYqc`GrZ<28E`PYC8=OY2orN1l11lb|knVjIb)=TClwFBe!m#$nKR3lwe{#;zL4!q!8>y&L_H5pX_#%rB5nM$^gt5tla^yhsWt(X82z7`N>{gP)=9(zNxlt6S4XWe!liVJN(CbJ0GS2ODjCNMaF`T{cBoe#<L&UsNZ?{go)8O{910?{&i_XRLuJ<Kph}$r9=vV}ZfsgK>0-yko?`DHu22kZjIkSMFg2FITLUX@Zy;{nWO~*W1fpHLAPXxV=SbvZ^y_dxLh<^3$R&scSt9}hLlAs^OJ5Zz+E<=7NN>N4ivfs_FuqynomDBjD8)f9W!HZ<wmax>w!g2_IjX(@Ycygr0w@=Sh`lXEQS}LUZoHEM7B&Q1lYx~`7miB_(uRK}GwWa?X;OF8V?rxzKSj_7cRMx1`rqkY5fO1S{S=kI)Skle!s*&(W(<=Joz_K~`5=K>lun2oEuoZGRAMMCXXj$bYlmp=eIUD>)AY49cGKjDlFcTv;K^yF$?!l0=s>?vILHdio)4vP$aI_VSZ<XmZXq9vdDdV5>Uvzn>k<({Q{%~vgXXTN1vwh{I2tSKpUA(Avdrd7+&eh6}zUkxvWeL%WAb1#f#Ewyi?L^kl2s%34gA*htiOZJ;Fs^^yT6=U<+#Rd{e7r%j$e<~Net0qJ`<}L$8wn`^F;Cwn#_w>XZlt$IzkIKi%>HXbi_tTap}}C-^n3AUU|n%Z(`~69Jax?N<I}b+lA%`!Y-h-Ed*c{A+ze~1RDr(tD<r7v@>2&jELC$Wwz&1}N=`6Ip5d%9mvLsIc{&+58YI#OsCN?6E|#&a;d0o>k-N@b@8F)^TG7tUL4z5{0>$Qp901I*{Xfpw=|L5zPPl>l!efI!0-80lid%`r86F`hgLZ_y5pW(@bYG?zk<1KSxRV1X3>n}}(XA-W9e@*XPs_5tis?g5FaL|jExM)zMWp+EhD5~~lNd*wmpoGWlcygsuo^LqLitsSgEWyOV5Ri=A%2zU5N`WgFB#U$bmU-vT`fR~WI~5*f1Y!wkF&yA9Gn#-&}zuZTj%IKj;5|5D5Q4+&lSBV8EFlBaS}rAB@Z#B0Dh&!+T1x_yyE<4nea!sM*R{h!!ST=b{<LC(U{fqQeym%A<EoaaCeKdeM646;hX-DPrJqM4Zm@~o;C|5B2&MfEl+o?tQ4wG4lSVey@|<@o}<T>f^}g_oQQ-=-7nEM@@|9-9e1fFupfy@ri{vC`fvG<En#EW6e)FUZC2iql`+9ywf=y~p>NXAHxMUTS-#>os@pG?u*=kIiV-D-f3;{xAs;(j&8Om*emq?gdI|;}8_)MM15_U9e-i~np<a7N5N$*ILC6*eeuIX=Mh=u7W$mwX5R=d7T_6lFz~3&(QA6Rw!tu0@3I1tC1wj0-Rwqx$OHIJRXrl|7FX33x^6nr1IBH#11^vnhvImP=E{0>$P(&ragJ>fht8|rz)51d4ywRV;lnA-8RDTg>`l?$i2Go74wlPRM{C=;ZlHPnUn7*mKBsJs#Slhy`!A*tY8CXJlTT-}>$<C(-xn#vjghf6z+P>~$N`|zs4OTV>3-yte2+Y7=dilt16HpH8)Awi}jNWIA0t;>p&${i|og0=~T`0aqUHdePfS*9+7Iblg+UN24Jnt^hJ$e~|JssCnZbvXdxQ=0ts49N=c05i!!~O=8MWm#+nRpXp#1_EKR+N%>+BcsY'
    b'O2_=M5yWUZ)5$N4*LSR05ewahW8PYKRh=YU_VjW)G~vLGy6@O{a1`4kBFMEfl&P+H!|dbVF>5)oz*iTnI@S&8B)UhmTv~j6%D3OEpmN7z6KQFS%#<WF2%zcfLrjhe?c86Rqj+Qd*k3lR>P3WmUKNIDv;vOvRp@PCo2h(-&=3Wv<a&ZInQPR$-$4NE5SlY-#RRUCSk0NBhXXRz(Bv`Ns0SI6McW^wUFtQl?omsAIoyfWegerDMAIj|OvgC*21+niS+?1{fKGuY)av_SADeoC!^17IF-z@$xmka3J(bYbP}~u6wc2dKpA>FT)w&nI$3)<bagY+TIjI}_hCQ9cLV(#zG|od`aY%r?5<LXoMiQeYTT;F!ogI`^L)<Jc>E-nJfXq0frt}}#vw0er{au2^o`av&aH_UedkBdyUd+^$woU;WE18@<DCI41F+)^(XvS^`_!7joyUU8|gzt_kvp<1`+fDjRnAE(<Te8uyZ75E{M11iy%wNKD>-F)ZZDGQR^KP>f|4K3>vwWVQCoIt}7Uv?jdsO!+_zp0z<KCw8E$MZxA_TksmEmT7X8hP-mgYe5PN(a>T>#Cczb&j`TTuqko9Z6J^$dys9YnyGaHQTg2f<@ZTO_J?tLw|4ziKeN9OBA*Yvu;lV60B-WAXVEu=AtfYtWBjwCsB*t+BMrgBN=k<rZ+mZ2<O%Gmrn&;Ry0!L#sKnDmZFJT69&|X->1A7fF;dg@3TqV(Os2sJXa)P@coEqL`=mFsdyTA!e~di7&})H(sbTLvM1D!Eq0eR}47h?SmsmCAL=37mVZ!l|F$nKE4AG-3*+1{ND&-mrz4g1gn2>#(h3aUlh^<rnBx>_?108I56fok<uxlL-4`A`ZeKnGu@ZIST=;MOClB2^ql47E*GQYz7{Qln~dQkG+4~#UnsWi9Noe2-3OuiAOU3<g@!bx)h`|Q3XNn4#2B*@K5>j5qs^P$T5X~j0_$~_R~WV|ir-GY{tmf%8c8@5iug3-LDX-?)OxGwNgD0`w*8mTyf&FEd~qtEoz!K!lAB|U#O&cFZ5BK0g`6&>^EyHwCA;`(Q8Y;$q*8E=&>FVKM0Sv?Lle?MjeAe{Zzd_)2k?3oe{86T&GA3+mB~HgN{ZZu?wI>Ha;<nOq>L}d`nj%1eR#(6lUq+55-P0tiljTUo=NO0M0pZ#Hb}xFubJw{G6`v7=^buvpuBj;+go#Pc$C{s8vPxjV1GT-mG{%VR9b$ssXvY~U?kB$HGB$%uqD;$^j;R3HRQDbU+Yug>A;Z93D;3adNH(AbP3~EGYwtOAUGr9(Z+XnA$$mM?KNgM^j!Ti%QfBG--xPG7bp@I?XVo;7_rjaw<2$xpK7mM0O|;C2v?Xqc01b2D4DNBM0e~z0EM^(HKMazfigt`D*ocqCHS&*G1rLk$yy&QN}(UW*X32;ciyC`LRD#k9zsn{2eCf|xM*t<%OZp+Uiqub9L$UeJ5|R|AZ+FZNe`tzn2TW1N#_0q(ue^;>L-gK6VexOh~7<uo(DiVC`NV{b7#G^S|!b*PQ|vn9-h?VtjWq9KjR`iC%7)@=W64i3$!jD<7A10e6$-f_>LY!t=y;qJ!yqjb}b9i?Qd-`ndSW;{-&z9yib0e|EcEip5@@SZ{!7;JzN@N=gcBd<|CDK&CYokpY_tOZR0wGbV}(HvoITKl&btCmqND@23Z5GAirU+{fvl4m1`ZawbtC|7fSupcfpuz(U|{;bu;eD40DgXVRm7ZFO@Mypjm1D_HIaI#tCpz%f*2$4EgB+<*WPSiVLsv8F!dyC{~`LDuzst*N^&7WC;nm*3~}nS!N!Ff~|7(Xr|(~!_7=V2lGEwTQ^ogob{+e-C#KMcz8`ish5@JjT0ws(N|N85V81GF0|DGnhLwD2l^6gISXT^V~rZ*v>LE6fpRUM<nbUBZ^#;d3g==t;FXNjG(A7p)nJ}^tF-u4TCSshM(3H0g10-&kXN@GHz0l?(*Hpsl0fV~A^ge|AMYRi7DO#M<@LUwHhS~{9&u#j>m3wA?lfN$h}?k_b;(Q+>J<=7OI#y`gQ&Gxfp`3toVfU>4<k?Gd5#h9jZB'
    b'1#zX8@k0)q@nBCp2tyGz<TBd#q)T-Q-nAE3!p?d^Az)th&arw3EWxJOCal9b7k?FekGN5sD(XKxxy>O`7{#Rnbe_;POko;`)gllekRsCEIs&&8EvA+n5s()65?Uj71R(oJa;A^d4#1tB0-&mro*uS5#6IHHU9zR8)Zk8C7!rR95-NvMZ^_DNzKcR)`eLLgLT{heeC6%UD@I6C$&!yl2mwDrM`c@P35NTHDcO*wmqg+nhCvNrEX^<dqrAd6gdU1S8(cUtT|M+MG#CyrQ^4-G~TvBf1?@d8WwQL5+tm9%{v0!m78;)ZDQxCybGhBOrhzFV84aiSS~1epn;SI~{2e=_Ai;mC~WGqz2&ii*)k<<T9KB=ZU)s2(}4FkFyI9wRgUzx<aKsI$6Zq@o5|s|D@BcZs6<ApQ^4{%NKN(*}iRecFpi{b8Yg?i}T#nUxO#TMR|8FzDD0*YTQx9)!-D7;h-ot-hR*L4zzFRiL8HxX3>8GMtEX=|=qgUSJYK&F(gQ{#pq%k%qjIf0C2O#4H;YN!?!lvo@@VzDfk#1|AVI+|3vjG#zHtuaVU=S9_S?W&m``-cX@V6NzCq9;?<Tt%*WKz<yOZfKu|*E<DzA{pZJKZ{Vt%YkoWArZq>v&)|7@SZ9EDRu3In{=`Q2IjSwFgUl6YOjLF4tTqj(3>I8lrJyL1W*G2crb-!=ySA3%j3$xnUSO3H7!R8pmsjio27v2K(bJK0AQaFwm+jpp;ZxW|8i;s&kWK4Y0&=+t)N9k@rj_Ig+{bM|dG<)Sih1QpDI7)pwv3h>BPb_*WZr|?=#+_6htXSEfYAv)e8%=O?BU<$GIEC%;#w_M=4IIf&8F^DylcKoPq?8C?l^G?1%r%r4#S9km%N04@rFe;ggtKd@g)ck`VG|?Dx&UE9uDq`4H@DF9wk^GUytYxg~3cpB(S0Xo!{>j^s>TyhvxIS5VbCHCVaBZIk7%6JOjVA4*q@GE3Q)$qSgDjpkSKZDz+!KAsZ0BCB#EB(r6UBBEPtKgkZ_sUbFS00V1MUGpWl+dfSy1COQt&i}z}T0uROk!vz>qy#w*E;z2DIin<6W$sSR!iz5Uch=O={h3wLVM>rvWyGsK{a#mZk3C?mwWpUO`VzjE1Bjs7OWWxd;3=H|Atxn;9b#zc!T^SV`0CNw(ZzbotDMtFqLm-8}5K{J`Cd72fyhRtG`d1f7Mw{6_D^=!hgfvaho^Npq7Mqm1`F`Daqj_gu-<BkEevETF;t10hl)dLX93`$YjG~)A$F15uZfGFme<@BPwmN&8%jp0ei3SJq{rb<<N;o7I<(TE3QG!QmXyo%Y<tf~RIAsFw0gQqInizpo#YvU@Qg5So`pzWr;1n~tC2^(t0)1)5|Dvua_TFr9HXrzs!6EC$H=B20%L`Fa@6GC}rsz1l_w9dX2%~k8s|9pbKf!d}3{fM?WPd`b78_e?@%$<ePI<tqU&kbZKmQw|el_7<6*mj$0O$1IB)uX155iM@68?nCiPoLs0-GhWVxXdLALG8@U(E`|UKavtlpVC#){3p1j9%4rH*?t}2(yXNCjmJkId(1q^ffKJS=R@*wR#)40Uu-nQkisnC=h89k~IKM26PUCiMM&DmBW#Y>*r~90(sn<E`2+O6G?&ISuSkdkjzwMB%PEqD;|6=dnn6B`b_tE%^ChRJP?k3mSzcH#&)n9A&Yvb5cM`Q+M{_xIxLqCE&HKs`M;V9z|6@(F8yA|kJ>==6_ENr*+ZU#Y%72x$lrx!`;y$Pofy>=lTX<*L_9|`TVKmaJqBehBHIl{b#`Kpo#xar1Q_HAnG1UK6M~spwjrTkkrwnStEeLDz>a<x<ckxnK@t$;-NB(Tz?$DibIeA%Dqns^iUa*L6ryI=u^TQK6gBL#855l-@><uvI<vuGIrWSrH&3-~vA)O;#BC>&;kjN#K8o&7_SjYtec0eRm7EY<Fk0+X8}Gn0G@vtyGKXJJ8<i>1EOpq!PDm`7?Yjl1&?Svo9+>fS7ClmMNBPHE3TxubN&VCuM=?--F_;SxImh6eOx`yR(5Ee4;Q;?II6~mDMG^(`%rakP@@34?wogqdo'
    b'ce~$=rlA{>Q$BCC1rg4`hkJY27R%Z`zP^=&YB!KI;B05)AlcU2Y1(xcw8-~&1WUrOh*nbV(-CLud?dd()v8T0&Ra<N=Q~G7;&C2W9$sVx~V)hfp1BPm0yB5)*{l#?xVRS=9kXix)1e<w(Mxbp^OP0yEAUFOc0spGwC74Pfe4C{MUg_6ChfqQ9DJ$EPx`fkeG~*Pyjk#Q8A^m;)TXWPtt+*#RVfE!|$H{>f^1_W2>{6aXc4zlaX7nqFrBr0thF==YOh{u#bj`=c&0{tC1wB*fv#n*TqCM7SR>T|6&&(Gd`~M&YUJ)-0yPw%x6m3{+ZJPklrR&L$banCD(kXQ93{BxoM^03(KcK02g#LYBX}}*9*u^kfjdgb@t5&7o+j^OaA=4%{*d!<ozh#Pe~RodAXBsayXA2<}-2}#qBC#<duXb?+X-rsEXXdhfB8lO5KjOeB>&dCANpFAfn+vPySUx8{wnm+t~&JWK!J{!fS3(r@N<LMc8IV*k&EDv9qx0C>2l&XJ@8nbFpeOLD+U8jHsRWS8!iE>x$H}hf%Am_I=8?6KusE>C2G6IP+N{JK|Go4M4%=w;*a&Jm*@|@?zJY(0D_@DtjR7$!nin!;O@Mi!Q=+aNiF>eCMcD-{~7=OK)6O8_;y%y|-9l=*!Cgumj2}NTt{Y+*I)-U<UeWv<hZ*AD9-^PK{^wVJ&aIXtm#)Ms7or2!!z$b#R9h=0CarNi%F`E<jmVvXFfgf&0M(j^52;#7g@O3PoDItOOQ%3GTk2yz^y3p+PoHKCd0q4oa)?8r5(|DBHyJG69>&jS|w?S1G=j(Z@ZVL9Lq;fYvOf`e`(N5W2%}o~zN=(k`Q9Q<}XDeYBZK8wc6v-jXNgTrGF7aJ@=E&B^E;8uhO?(M*Q`Z{c@&HRG^nJk6o7E=j?f`(y#Y06W1sztra|U2b-ipnD3>zP_=UP+E><@eikum2a=q<CFbm%U@@d7EP`6N6Yd5HaGC1M_Kpt)(9X8W1t_`HnPx4jo!X-R?~ZCfOhadEMP_8i6o`uX*0DLPcvSfS=!?EVa>_$uOBO<t)LlGOZv+rn(fr*%ml-*j!|L~oo5+V=j&7j6?4xxmiL>Af(hfImHlw8d+Q<pe$t8?P!QF)S1ox0+G|P=;_q&Vs4XN`e4aE8pmQxosjLdnC}tC4#IBF9S!9Yj+%dK=TWW;N9m}2z&(}5-SG=YKrZP(8Er23AL<9^%^WY{TwGWql(naFUz-a7s^LX%~$~YC*_bLT$%a4yfTar~|36bSsPZ-T2MDjzEg}sVG@-IcjK>9^T6^+nO^eH%){r)i63BVv6s&ycb=EdjJmIJjFO#l@ecfkV(tbZe908K7c>xt6z8EH70-TW82O03jKB-4NC8pHX%p2pX&eds8RDorXDFe{I(SyKJMJZ?%VaE8E=Uwg>t=6QNWrsW$!)5N5VugnYZ^1DCkHFqCv(i8D`6jIqMih@%S)`UQ>>TGbsa8^W1t7b1aN6vZOsAH&_0+RW|4)kI#M5s%LClAS|6lPGc@>*MTNY%&%iS^0I%x|>hru}?T&1~@81|*j%*lEPmH2@G}c}uD9H7If9r}y&wh-|-auAtEDx(AGllkugY7x2hiB*7{m#eC-oet6>~A3UuGPEEKc6}t%d_K+7uqZGrUK_gJ>qRep-OLo`ttd0Q?#uL`6#^_o((tH6FpOeFxm>LecX-}+6e41`~VkI71#QJ+yo<Jc_#HFq8UK3nD2Sls)UX+j%R)|(;vH{M%s+%A<(^8<9p|mvG|KFa+<VUs`4A1}IE=U0NkK81}W7sQ{S{Ere{wyuWJ_g_?Vy>?V>FdDPpNBb`0!D7zEgY@xa{e(oJFO$9Oiz>IS#QqPr5+L>ekz4y?4dQ}4kGudlP9CD>dU!NfB*~~!J0uSJ+!y{2BVa5nmC}taI75h5u>hV&I-=CfkU<x#m3A?Pf<uA;C%@Vf<WGj`>288>Al)~p|BOd%M(&c1jA=oKjK;v{N;*sw1#uAAE_28u5eyF5H66HSUTLW&~+=EiuG>{P8ZR~O4=;;Ve*d4-YHMqwzjYF`JOHgMUT5gb#m`?z-)7$H$Cg'
    b'4+B#LCG?{T{7O?v2hWw*{3Q=otgjq??7b`%KS|SLoXOGe7`u>1g2PvwDS_&A6+v>UVd62mO%SAmtA`9rgoU-hU7*cv}+2S(+w*+%^NVd;BHVZjJp~e?Z`d;4?dXO{*nDUfJ!%tpbeMB;p$!o|S_9Gm)!HnRNN+)VNQ(P<&VO2$8ys9nJu~Q+b`XQn;a~wX5n}$tCm94t^*WaiW=(i?<k|G_rsdz=46{w^z6`C2>99=zD0`$VB%IP_)3n00B#bDP#2zyb2+2|jh&hqUB<@OhQ;!Y1$JcH9jg?dZ)J}{zb7)s~iAABS)2fVHpoD%g}FVCPw&q$ib_iORcOH;o%HY;%k9yC$P)Os^lFt`Wl4o!^|nmgO;AoU|flrHHINW`o!X5!LR$LDn99GT7M7-hg2Rbo|j#~|kNw4dm%!_`g_ug;BZH9;!z>q6~P#4@MCb=0e+MZfvk8j22{%upg483(1C7^UD^<X4u#BdTr_+xqVTT7%N!BWk6$cv-5?V7as?^Rp}2Kv|LfPx-49;YoFzE8~CdrfPe7;H#ZXTKyhpq61}YqTgQ+{5bt<$WVy=Z%ddvUv~GYSFjPtHYi&RF2+^`{I5|P-OD{DpR9Fb>D>Ku#~x1rwP$5hw--0&kp%!@+pr`!DEC()!WA^}AOiWM=dmqjRNF>g-%Wh#fd)<5UdKfR?^M_kJ{4R0LKN;(vI_JE6l>yqv{;e@id~$!j}{DRn-RJ30@B74D-;AeGV8NNsh!1hr2Kza9f+1DQ9!$<0Jf8SI+hjgsmdOjq~Hd)6hV>rEvaPZF<cCLX;m(=hAR00bx$hH6$XBrqbbAiE!uMEDmH@vyJqXkzV`FP(1aNAAg%_B88Oy1KO75Zi4u}ild|yq+fEl6)0ze2abF|@VvG~pRmie<TNpE?@8op$iV__m4zWS7#J)=N9bx$MkQe6<!1YYM!XGe*JAi^R0!|c|!!+op4%z8U$t`9?zo<1@#a~!869v;qsPRdt@CSDwtf8*mzY}jD9n1s2A&v+;iKQkWS#a*1u;^`Y2>A_M+w%sKSJA8<nSig{;1rWAV0Dy3tWm9J4a8Gx3q?j9>DNQp<L3T4fzkrG3_x_a>Lb*%Hm%gkYW-I{tP|r~nXbrJIcg1Z0sBbGQ@frEI#C^U;H~G-TTur+ArS6?ppMNet-W@S_|Z5*oUo{n;H#*O@(2vvk}{JD1Bwf2DbmhKj=H3|HRIF9MCpx;nHV<)yIfG{J3FOZrV<zmG&vqyb>5>HA_wt#s8tzlFJXm#Kp_;93_11Y8hy;ykWfRM-#MlDvt$1FN(E-gada^>^KtXfNWj0UOj8RLXFnk!{yWEo9i@Ma(;~-SlJH(W?u`kzfY@2>ggd-v8^o=QVimfj4FC-9;N_b5ALIeEYR1t)T<F?p5G9zSFD&)1!FhJp8=vUE2@1cuOe}<&$C4<06_|t@>y(t+QGJ(b7>z!sF1m}TFIhhqmFgcT8?p8!KmfApUPX{uhcKphU?ydAi(sr#ZaREeE?&x@g=sm=<un`H3+l2Q=jC^vcJ|W(HRi9i(VteS78z#U9#qT{a~BoOVg$b_phrNuAI~}-8esoMG0q>QM7sUdVmt}?Vs1~1=owJ1Yxt45;w$J@-qm=S*1anDJv<Mrfuws9wL!ZmeBw5Csj420ZVND*hJ)<W8}z8HgXEVrV;UMhr4cZY>HQdVdhUtm=WiQoxl?;I6)=`Jq6tfR7>wh7GWyC{JaVn4E!<kAB0qv_VeU+^`7_}t<kUi}#d=->=sq+2$>9g8dSJ$y!_*RY7YDLetzHQEC)rLeVWcFF$}p%lwme9;y_&=E`4>{4(rpzEgD4ig!dql0>XcPmoTmppvRA?ABq#n=IZ_XES1+XE^Fg{kP4W=9g{9_XlT&~Hdkckspgb5vObUEmB}tZT*(@g8OJ0lmyU<xGauzIeAk4GA9_P|bZS{R$m)ZCL2$Y}*>fJK)a@O$9yEYa(7rNS;spAa}lBXy*-|J6Nh!}#+p3FXhB*gt|70hpiuL~=PMhlc=-Y-w^tSu*+Q`;F%u_3|_zd(w70}Xqec9m6YE0C}F(pRlS&ZlRha<OX0XL'
    b'XnQsQJgqzQj&9U%56UJ!Mt64$S0&pF(~vwk}JWn!3(*HF0vH36V+Oot(xsZA<pRrWgi$dw)<e8+Y^NZI~t7gw=1|lAg<_hT*^Oe@Dc}St6mPQXc0`H@w6U1iaix^&95WVND9MO?ERxI9I@}Ky`_mujY<Zq6AP8cB5x`_bNyFSK?d;hur~u!xb#j-8;uBqb?>}&UsJy3>bQhl&Bkrwr5C`ta~2+8~(C5-3^S&uAnlv-Aux(2r%U*At<_3w7S1eVH2b-8OKRd5%$GhOe@iQa+~_^Eo~cDS&fRcOk0U0O~MTRF7juyci?pT{U3d(Bgj&*+$fAyw-fXwr(e{Vqtfod`f)PaueJJ(1Yp(D^Z<<NwT-SDesrnSIK<Ge45K2(XQdJ83A@d$67?g)zJm5iv=CX5OUIu{?F4dZOJSSi+ysgzkCUrx_}XnFe0-|*GcFtkRkx}r%gBEukbiBCf$gguY0RTB>rM7Kv~h~e-FnDTX8C1~5YPk&>z@Rr>H06GUeJG)AduynM4&SXO(b?faEdba1jDh@jtPxF|23fHAKbgwyDx>k!W(9NZ;hQCn9P>=LDQ-#u7Pw{hHV@nA2{L@lJ7pT&tP7T*KY8FpJ^s%wv`#l&)Lmn=Uyi+fCs!6w`N{^9+F23hx=x87=uo-`uzrA44<!R#d|`ucMTu`V&6S?3~e%z+%w8$vK3Re`M81H;{UqPr&K2sS4JfYb_*pC?)H%0JFOgH7_Iv{IkPZcAzVb3H0%{IW9-BYxbS<0TXFJ31C6{BQdpn)gGc1Ao<Miso2!7XU(@!bc5aL2&F^ZvSYgb44W^fqv?|f+W&;2QX`wpXeYD;35eK2M%l=<#8O3dui{o3YV<3;|2s|ADMeVSG$gO7|#2o_69P9EzzEkc`mk<sMId)}J55vSx1!L`Om=-W<Ej6-^)4Ak)y)dy!K8mbhV)q_wa?_?4AO8eiTYjuG!2NgAt=u>=RhO@8zWt67H7C?Au`RgikA3(huydhqW_-@)J|u9ag(#+X4yC=h-Onzf`54k|l-v>nQzXC96CNAlQD8eJmGAY1<U$<+3;g)DuRewhm7z%C;QMCvdqCW1@~rJURLLV%@(IrzjwEJRkWD~mf>&||h{;HOO}Cg?@H*t(Y}KA-zGn^q{vCNNcdR!RJ9k2O&ys6B+~{?7`VTzDjZp4ywxqf6W_Hw7?88)hs-CHYMrM$~g~Mo~QD(vuARpd;A{aJ_j<y`ErS2uGyUh_NSJC7}sX57*{FMUlr(eB1pi8CFnpBYKqt|`bPSDQ}l50mT0doYhr4nb!#+2H0&bpzdtRQUzqBe7<Fn+-N#v50nYx-uQ#f8*sVptN~S39ryl`T=Wn&39k)z=i)i_*h9Rx+FBu;Sss!W1?9LpQ6fbe@|QaaSKd7vy86_bKG!H_=whj38o1Yj(WLzJJyIV1=9~9A#l=j@je~s6!8`%mpBj8XdUOr6ZiWP4UBg0!HS0<-x?a1X&dv$vu&voh_s)yMOp4La#s;pf>yt=;;?`bf&xy&+I4kqCFLLJU?7e%w)(p<}Ak$DDUW#*F$UwE+*$bx$X5u_w0RJ1#Xai3AOJXO&0qK!+W~A-cd@ZalTc?!eFc;Sf3)^E@92f;|)8dyogjtGs=yZRf#VkA<Z3Nea#avvE7MtIx_|_+l7hC9zzjPpP?7p5ay4cuDAlVVY&+QC@#G%kt<NpNy`$~KC3X=2Rkt|s!KN@x!t&M7Q2>@qNyLh5arI(?`p^Tr1fA|!bBC#H&mgQtZZ($i0_`09h$aFkuGe}7yi0o&KC5Pmt?tmrjyd%v?gO+9CVx>Nny!fYFG`Rg4L-cCA)w4=OzMbuGRxt=fH9Z1m*pQ^!aXHa;zi(E6H`8Bx4rVJ<yjCZx8Kk)KM_>w_=e}w4db?hMM?vX-l`{JdoH1<?zV^M_2Oa`i6pMn`R4=urB5ZR--QAd@iK&dm+#@-jaQB|6y|>DPylR;eyvMuEw8f70C-}TlM@n;B3fuYkzptKr#jP1geWzx3srphp1n1wH6b>=tL;-5$4YgO<wX5wlaQxBOedFF^VMD?%MdjTv~yllV>dp-%0{Imm*-i'
    b'NlRRk+`}mLzK*z!NZpu}7QrAk+`OiFQU{{DM~TjHbYBAh?1!C*C!B?ks#z(g7Tz!_TX8KJj77`fD*r<>B~gJEvN;&N?J@A!tpUDEH3ypE-NwM|FSY7j^e-6B*Xme2!xm)v31vjcDXQe`Gc^Rps(Gh>p69(@^7q0Y$Gz5`Wvgt5zv5F}Wk)pvQ=eB+Y&ShRpF*|d4wFi&^WFM!2<5u1UFFa*lx$rWOi6PZRA3Nq<&K9f=+SFFKa@0DtJm!SXF>U659ev_<YA|TcP5E@&8M4D)JE0EAkEIy(L11s`h3^3HA-A_w5xHdU=>tkn$`apH(aI#)cNwDa*_qaw1h#T^O3wk<>TOwAhIJHMEQ#4nB2QD^70tFTIH?0{`%#S_qXZ&DXS{Uep(|+E1uZ53Ubq4x{vtnnOrIGR)i~SXvt(;eQmR0>Hn>!6M|7TzXCuSKS<<BB6l+PbJ+_``L8PA3)Sy^pLaDizMO;^1-6D;d~u{cru*H#1OE}vIp!M^kYD<0J53*_h}+qsBws1;iyNO;6Lt_tTKs~8j-SK<OH+v!c@CKa;*7Eutz2ie<sGZii{@PE$TwgdpJ=>md0XloqWNckqU0~m!gMKb6i@DjsEE&^?l;pXK@liLMa$2VjWH}4*Lx#jGK4sC<{k_Lkq3O6VmyN<M?<#HY<Cg5X4cax{gSfBAQenLc=tB-lw^mX#MdJBGtoA?o?Qf5&dI;V79DMT;-=24E@@>80KLZjD}B<^4>Xx~K@Mk8G5)%Ih|duMfx=Nsee1w_9Radm6U~an_>Q%6t9sWqqh#ntx4cV2MygtdZplk9XhRz^l*^Lve!LvE00XNLTqgh7L&>~#Oa-T&osvkh;%fZ%;!!?B)I<d$<SxQqwcn&^-s-XKvF?5(ln!9ZO7v<O23+-X@*%UK&iuXasQ!h&5Z}OHkq>bDZ1D3Airjc6&kUCck+KZcLr`%JmGeQA`pj#8&@eo1kwU(`5V9y!@3)vWaa<~WeU<4RLa*B`;1NWZQGMi85O2*>(A4OudiQ9BnKvBOSkVb$J!KUxxZ^SW002%Sq+~t$KkKk$mS0*&b{KYyu=`%-M>`3PK|ORH;*hf?B6;dpUn)I)msuG+MJUs$_^G9#XVdo}*yfz;r+F{gafx=gWX~3j-N#(+>4~*`r(ISqG9g<{zE#iR0}*v)vX4G<1B;S#ytbnQnSTI3%uGC}WFeKqm(~S&4!ci4l9JEtw~n~rVql&_p+cMw7>n(}zgqmqq!w@;K|@Z2jk{4-^Q$bunaD&CAq}+8jv3sXJ8+@2X*7gc+96*OJVzG6ZcpB^a-QKt&O{V)nB2i!u0S8&q#wmsR$owJtc@9S#~I7imlPN4yr?7!p8f~i`?C)m<FaZQ>4@`EsAfHl&i4fk5txAT1@G^<vXMFjf281d&qCxeT&6tG?60FMqXyJ59Nck3H~lXBKkni2R@Z7Y$em_G2^kP-MjfWN>3EBL-L!Mh@PduruvkYle5~YdD|)`7Q)FZnH7U7YH_)34zS)(hyq;2rKqu|Flha!=n<VK9lBIy^e3stDxXafALS~fX)G)(vMEZvK7XiLWE(_7~iGuOoD7xn@UacnJJrru%@|v;$&~EGDC>5nATR==jKYqUf*VD7XWywUBws+u)pW*CiVM=7Dh*6QHr?t;%n*C5xi6&89Uw6BPCsaY(>Jw&$&ppwW0^ab6HZo4fxKg#8A|XeK#X=na(K6Aq6|xTlTB^nVU@3Tf?z_XR0$VJ+DxC{qC(l<~v(EH&igN>!%n{<z77?*gsCMR)ruD*aEpApS`<cw-;pRFY2C1QPooZ7H$2_!GXZGkAxghS3+wFC75L7CJjxHXB?_HJ&hFl^-7i1INaKp3}QmB$F!rX5s)6M#o&;p6FQ^%9*7u1BrYy{IaefDzgCeoJBm@9Sj?}Fk_#3#3;x0b{Y<Zig{XzMzSHBG!X5j@mOXEC27&kjA?b4$jGcl#D_-UJ!xh#E#+Za@qdjC#^#QO-diSUO@}Ot6hNuMSj0u2M#h;a<`)xT*Y6599CY$wAVYe$Pg;h_2taWMY3(_>5p(^gCA!cr~?~Q2@1SIDNh-Lhr'
    b'WnmXYy_VR<r8lD!D#+6hOXl_pI%m<MR6JU6WCg+*3~rf<<EcK>=Y(WCOuj$Zd>=Kaq_s(CS8kaME4dJK9JMai;8A<JKxRF7A*GtbQx#~Re<2ApE8X^#>93f!q?bQKt;h5kCOGtUlD8uh?Ng%Rqr;c{+>CTZwHvB+KpFp2I<rF1pO_OqZyZ^QIdT!`eYw>C03#r$;%XO#G%Vb<?^0DMISX81T4E#J<k+`jl{2StO+>`e>+B1XXS)q-xFfi6S;2nzV0vn%-NvtyxySYCf<kcWxEZyIliv^9+xh*b=oU};^xFz)2h#+#re4Fi{nBGUnp&&KSc7MX_1$SIk?vAo+;#trm;nYK{TewW(6gu53`y>R@><a@2;$40kq0JVD9NnVbn0erU`N(IY`Sr&qJIfH)FiCuxuD0JBTJrO+roRHUL=Fr2i8Q$6joDxIEv%lpDv8145RUM%|nCiSU%h_U;{Rh}JUtZB<>RR^%0_$xHM$2(GN$s8jU}KA_f_o~JX!6R{8yI{B4Q~N-z)@XIrGRWa*z-P<75qh&-D7UGibZ*YtSO2^Yi7tte$#}6NvFGRO{O9Id48>nwTgnAF?FsuR#%_W`^%p{lt6cqP9#48B|$0?I@ioWDPnFRn$~f`^=Z$qdU}*sfg)79!6NC_YeXqIbngaz-LqnXebqqyg8B(hZw;l7lPvJe{rbR4v;iAO)S!g8!X|c^pHpGArGHym&r0b)uPUXo1VH0<#L4BiGlD0zGbAgcCHn*9Ld{zf2^se73ltA|e)3I)JYwIe$huA8Odl%67NrNVYv@l?8b)NUR@Z*LDNbV6iOEI+Tz$b1rofpojgpn710q75i3d1>^|<@Sb8gWQV<0a{+R<u>20?H{hG{wH*>hzuVB$l<gCjy3c?Gsmsfcg$m?N22WX0^0^3zljRw^6tktFLp@OBDFD{#I;?f|H@MstWtpN{-(h}FzPLK&LnuzgN()3@r71tzr0u|eJ$_yyJ%_?;5=8IJtB5lNos6y~c^9VRfT(W}U2u69oS)WPoon04)!sYY8>923c>83K|rK{wiO4wpgOL;|M-P&@F5d*uL=$ay(hI#=b8pHB^I81KqKl*;7bpt^{slhG%(M5FgSFWFIm_jS+^XvS?}0?%&?$f?V6eXr(z+!m-TLXlpES3|S}RvNhRU&O!>F3-r~W2F4;En7VsGne=c;Mt@HTNK}3x?|2(xERBW0rdCXR~BOL7Z=E|;@&cW)BIGk1KY*%Rt>xp>2YfKp{BxP6U-)mD+iLOKoYbuY6(BH^SZjFyc;`CFM<J_XwTcB%XyER+Bx;^NIlZ0S+gQwS?yQt!fh@57J4}=t_(<ZI)#)-Yn7c!0~idBYP$aWpvyRZBn9IttG7sX4+qP@EJ4y<P7`H~d63x|Sl-_m4B%E2r6RugV=hfJG9&7`>xGgZude+aQ*TCp^Aw930sxVJi(SYdtkYr1&e_P81}^PT-2>g42us6LoR|mt<*<4^HCr(7cIn%nYLTDDwO?AOdI!QGA2#-2u6W!4g|VOzTvVe$E!sYhsv8DLTINBw=6lO&-B3QkhO&D5{C?y!fiLnx3f=%8Y$i*{@g2#+zl`BRr8=)`*Tg5p^r`BqXoV7kw1WFy(hu#3$yl~ucL)1udTVB|N%&Z~wt`0L96{jT)q&kOyx7(^BpYo|783JAGBz^Cj%)vlM9oJ6TLuzfba@&!8w0ml6x1G<mRea=#giEg1u=mrri9R#E?v*u<d5n|<O9}CyYbM=PIeM1x(c-Xr|;Xo81pjgwv0*6N6)kGak45|3i=0!9~L#qu0**tG#L(_`s=g0@{7k64k%E6ys5lwXm<Riedrrh;*zeaH;c*=q&um5^wMBWk}nbbpZuA{CNN3(yz28`zP=*I4=p!^$G!M#43A!|Q^KaC)~^LMjI0P|1#?_Bs7jOvcZMDNHb;L}puUA^fxw}hw6wJk7L6AKU>$j9%yB#AFrG!k0>ZF)bGc9eXT;C;Ub^~GUt#Nr0W-nu4kEcAIt@qmyWQ!nBJ=-S>k;E0bb7j=@g&%9SW7^x-5L4~|Mbs};Y#H%%}PUE5dq~tI5=w*F!&8++'
    b'>!CPZ3HzRgswf>oA(*`Wi(b9Syn<0I5x&sf4+DspT;F^3JFliCPyG(fV_F-79dz;Ahx20WMrk5y1=HP9w{v;+JeV+KYiEn1?pmOIR4&7eUEt0(aNKzk8ogh@zTmtAjH4Q0?G+cDQOJYRCrzB>sQKi?~RlyqX0Zq9kHK1L;up@F!9nj)rrT&ux6Xzcgzzp%ODJ@GbHXnue$Vh&t{K}LUNIWN-t-f(p$TaSDK@x3EoojFX;DvKTwzF^?OW`Ne7Tx^kTNmCMkv;?rr56jCo!lhn8q661kTeg&{2-WvdOxFMwn@<<UD^6)Mqa?7S{@%n3n45FyTbUuxZD^6YFsbY;H^eeMz2O_8ErTY;#<_Dlpyil2z8xX>24b-Hq-k_dB9wx6GQn!lXw5*)JK(EIxh-Kf@z8yJ6iH(@uFMMlkIJC9<w9_mHj$yt+p?ozrNVO$zY(1021qT_dB>YxROE3^ef1sCww3baFU7t;0#Vk}NdkfDG|IqcxW;a#1VQ#{&^7%$OYbMAPeA(LyFrGN7ep<49(DG_AQnSLSLfxNC<WQcHTd_)kKZA#+uDM0@sWIqICJFK|fsk)!Du>ph;S&(j2k?{2df#Nu-u5Tb8m)X=2UNGBV!nw+O=89n)Y`PU9a7T#I7EZJY9KB76DT*BCSJfjy{F4p>lEPskgs<LgAlL~D4dyF1jAqiR0z=4q2!j}CjjI$&3cDtrx;WVRu@7jhH_yQC)ubH;U%`|&ok6kvD3@i<o6f>eNfZ`3lC|snWObpp9el7mPUdp?tL81vO&#Awy6B-0wU=Hhy7cMtlv0Xt#F&Zk;^|UdN8!*|t@CE+fd_i2@6F=-bjdsB_5(7ks;Vc|W;tg4UB&z(0t`TYe+1Fu?I1F;CfFF8Cam~OC)9L6ai*&GwE=l%E?@3zvPNa=kRG~<7@wWDI;C9?#0N%PUN1x^M6fJ+#T{PUo|vu*H0F4f^%dOE_F{D)<);2p5cPyL*|Ty?Il<L*(2k)R)C<02v3gv}xTv~cjYC?$)Jy<sP8qZ<tlW{3$ysv!G*<sGc`v?t5y99W6#kg-)jNJ;y2_STxAm!?2jhO6rA|}1ySg?N#Ho8Ft!AZdHaGlT$zn4+!)MNq*17hk@#;Ah7T=DNkGI#+4W4-LhCwflusv5WO5$mYn_V?~FjB#yAC865l=<BCSfXfxa|5PKwHTKqq(%mJBMMurh~QjPC1>E{nX`8SIfyHm8CF4Dg@1e>o<$`ag0r5g-T}6nk$OOwa}>Rdzf%g2>5pmE`G~d-cgt$cnD{2VAv3Au7v(0(sqCjqHq^!Ys1nGdqJmqn2O20NKKE1NDIImk7V$IHTY^t+YG!ggx5kGqTPf*PioJxi{1cB~ns-#3WSoJDyF0CoH876ttc&2OSUU5q>~6e*E|EoR>rP1aTpP)(4uh$n7Hme<tSA-2%zq>}l$P>@TV~0&+BU}-0DRDb65K6Y<&$h-O>j%ma8b!^zy3a|&st-AwqFek>h8R!8rwyC(6335&tFW_8suI=yqd?TVYAFjPQ{XImD#>z6n;tJAZ1FH<gts#Q+OfiS#P(i4JJ?uEu|W3CB`z-55}Y?or^~KQ^``<kS$g%890CceJ_&HZR(KQ8^%#qY^YyFMDiDOGi@KYXSKC*M%4yneC~TNZ4QX{;V15DyeVC%j|sZB?s2i=LL)PgzH15<oSppJx<#3Ku;U20IZKgd$!hE`@i7OsDOnx~HqSMPr+gZZ22p|TM0C$9lLW3^N6{cirfPvIu$V<~F@<yWgi<_CqT@;YJCQZDngEAJe(#75q@-qhjQ`vJscGiPeUx2b6cr?djE@2qJA>iBtoo~C|LA<78BpKW^<p80-i|af3K)Lr$l%g~U&?yx;Rp_3xBW>*)V7v~#HVjVx%7zTSIGB|p?$!M4WGJC_zv?)Oi=MY)^D;tX`H(3fvKO=Hxv8~4T(Q|6nb>SU)L_fc;y^UUf^rw$>~TaQRzPn(OrUSs|{5C1Fsr*jr~)n`m>pDDRk?1G#ogUnKHp*@nBCB^&C{~fI3B3F<A8w4T}-;@CV&!iQ-|07LO<Z_9Bvun$i>#ugiCAT}&FXV`d?'
    b'A+(l{2`8?7E=Cf*K8Hg@;t+-Na^CnJx;eEsd2}P`cOE?qd(bIiH#hG7Us;YK&1l2L8*L63^*nh}X5@rOP#n|Ygx?4xF)nty&oyyHj;g~fbek{L0Jp<E+^g;lAjK9f=-^h<}Wny6dtAARin@s4Xt*Z0~<`6x3^$djM_FVX&O+XOzKgb97YNYwQ9>+zCUg!ocU&p@S8yr!1)pxDRF+ePg2rlUN>(@r>7FRNLWqcFLyB+*bM}Ks^)!?-KC<)2bo!aP#wBWkmW<AOgIi&RBAaEcFhdMbWJuXV<n>o0kWliWDITYNX&BTVH#7{NP{ATpiQdh(SKv+Y?WjevVv2AOr-4{e?KSYU?&<P*)x$y?9#GDd4-~850?40+e$8E-PvS5Ut&jkm46$$T)|3;WBoCrU6pJmz4bDK@8`Aw(Fh&L-~T7PL#PB5Mogm&gZjcz4VvP}2^_#tRZgKy##5e-Mm<&o;0V^U}z1FsZK;Du|1>;+p#Zd}98-7D=la~qIv@XBG7TBzGX%5%z2j9|V8s<azbRU^S52~-JUd)aT}z;U_2igX<sR_>SyazUIphcY{d*2+G;%@{42oYc0EQJ|2{%)Sx=IM|tRrvb7+Mh5|Syta}}Vj+N$CpnAwYsPq%VNT-wBY}fpwOprHGlt23L)5*_9cneD$S1tQ6FDi?NL77A@AZLmoF@5dGp>MWz>x{{E6T!I?QqK6(T6^JeeA&AR{U7Jv*%eMXm1EGS6QQjF^3D-OdC{WBJFiNLiR&GTNV|^1u{XH7O_ooX9pV=K&x8c6{;pYkn0Al;nn{>;bYy~-WB^zf}~u~j3<sx0geXa8-Yad_iYO2sV*++%jXC$<_wsnH1FK%+2z(>=H<wei%Ok2W0#(fevb_-D?oi07lA4B^A>x1e&vkmVy<X8IAqN7*b4CfO#@xd*u0_LSV2ZQZ=qU`hCDD>#NPph7f2wLYs3Yp9gSThyu+_MQvnrs95E^UKU+Wn0q|Esk&1nMiO>DFjs&MT>C<<+;{b=?zFAMM<^}>JUWQiECmu_fa|=X9t=<@2u7dn35F~4s1UedFtPqN~6zG}$po`>v)FLhGY~Ff76X%$-gR9_L<;~{iH%2~3wxdDuFbQ=G8E{-4)IlRmVL3QjF|G>yJyuAYkN{@@+Uz#Nq*$`iFlL-R3)vfEZr9IK`NFiCryVnI(d>7FZ5cDX5JOkca6j1azOyxq4J|)|n57<G(WM&#Hdi073Cc+H9<cX<@Z-=WpwCDy>xS5ALQ?D6s%*TiVSW%}P2K7s9K2w{)@YWs1bZb(z<>1aS1{le+nqR2b-MQOBX$DKU|jz9C_h~R_9hyNS(b`HEw;2>rk~cHq^DYeSWU@JgIYZj4J>F!Bg>RUA?5F|g#t`dfFwB`t)VE&cPIo|=*ewO=1vWK3Onx&MaWIW4Zy*mD|0%xW$lBK$^%LaCu>2z0@;13LsbCF8)BRg23ljOpVQnolEowLk+t1WDu0ceR(u0ODfX@y<p9-oHM93QxD_f!%={}nBxUv_J0+Q0k9S?sB&k}IUgb_4jj6W&;2Eoh_C5MSn1J;>7eLdsX-!|ri<PcsH#)ZW-K(+lw2_)Vt_3ea^Wd;Y5Q%@378n<7S<g~&E?hh8a)qKwidGO}yS&KvT^(8*4XrzETQ)yh)%;MUsjRe$3Bd9|zl!{IV>}<IWJ!o}<CRtIpIxnF5*pT{S9;D@Yyaj2A~{IyQjHTnh6Yq4Y0yURBmrFhZiFF8i7NcSNWkT%BR-H!3$zOiAD&c;*?>Yq7P^HdMdEmW^!NfLOC4z6-IsKPFq+njb@+RJ#J5C<&tcyNbSYk9s+Ss5qO$bg5M*e^eiA3=#<=jeZr=Z_7t4rh_@FR9)TyYpq{Rv6emNOI@=u7YrI9~;3t%6TC1z?9`EEXC+094YJ7dO6jewV^E#e;9eOPKE0apFrXM@d9rNF4%70Fkg15=L%L(*Mw$i0cH+UKD~lF<d_Y8tM-UHnVp<kFL2=6#n)`FU8^aSbsl?wamKu=)&iZqld>DtaAFHukodqL8&QPB^%1JALjWXqLmYpgxhSsn&IOndp>HVV~IbNC?5hylJRm&S'
    b'sohmfRy6Jp8?SZ0Lrc=%nD<5cb$YW^^*B+T7kK!g~Wry7S^9J|eX5dIzqSQy(oolFz4{qI{Wh{$TuiPAZKAB6Al{c|}U)$4z<Ms#lwGOG)hunPNPjD<Vs_z%|%@7qHg5!&{e0bqTJubOJCQ;TuZ+kv6N0L3F!Ua;Y_O+t#Qu3cm5leh118nlfOW!O>`PZ=zY=i%^=;47Ck8{dpSkup@%{NqZJK5ZCdoEA&j8G0>`!fl*(rS{+`Q#Z|c7a_>wZ1pE^xWC={qVIS2yQ%Ax$JKr)Qs7U57W7{+E#YhcJk?s~;PuL`)Y$%!)?ObsaqC|!q^7oEzK1Mh01*vr;YiVKbGsM`fCeVE|Di?&9WJ&Bf)0c9c47<!Hgi;}Z_o8S#Z)MBDdaS@7^)0M(TkNnfM?24^ljHVMKO@c@TppR4FX`X1J&qDQ;AFbppCch-Mz(_v5+!*>f%|r};pNqG<5WF}SBp%rF=)tpyz!bNhDMXMUI<iA*)&sB0q<Twbq$qX$s}#)d-BSgw7sez=yR-r)AA670<F0`?CmJF2ZE@g!y)IQRM^HQv7q<f7+2f4_jIHGIHfYx*ldu?kHxZkkE{{cz3xd97gr%NO25?wzSXy;l%^_yrb!gejynk=1M@kIDews#B(_Le%Pp0No)xtRT`_)KLYmM$O*mVt@BAMU+e9-5A<3Qj^*%Ja5EeWEeL5Q3ISfyR@GRavGm=Lwl5Z1x0~1wN^S^+7-sGd0D_O+4cazFPrUYoJw!+7I8n?7}c259$>H&It^DHC*J5r;PZTLd>u)?@#fyjfWy{tSYazoC^LCTLuWYDJX>Xo!dFgrHvOMxU;z+5*aLm|;8BaY-I49--thYs~SHhUCHX)6Uj{8cC1{g)2L0`gvSW=UvU*Uaj2VPkzJ1*FK&<fDgvq3}r3RY@02yx0=BpGS&L(dZ8mdu7VQ!5{}yrd!>7daWYm9vh(>VZyB&%0K55t@B6Cq6?8~(uuc%;L3+;emUV5`>{z7$mWO?*g!?7z8QZvW6d;7VuIL_=puw4i-%1W7bFPSVi<LR+Dettd56f|oIn3>m!`~Hp@rGLifQj0h+!lz?=u^^oOL~Z(wz?N-L5C-uO0Ca?4SZ-NAXY|Z|_6&3ZFVl=$QWDSl?Aw8E?nkn<&cGcR?BdsPh(Ze{Sl^YAU9QO%H`)Lk*w*rL!4%=R#pltbW=UWpbD3;EuHQ`@&A#{)~un03*9{e36{-Q0MdW5MEKK^`?J3(|nthSY#C9q0{u5!g}t}-%=WVS4-;8mc5|L@^k<_G@Tc0V-dCBk24u8oCj_zbA+D*cTH7p5IU?p1FqQ4I#QH7j;chYm<kPk>J?u*;kD+5mftBe&$Yf!POnBG?NLKLT+$&PCz%&i4wG@*de#c<>v8yjT?(Fq+7xkdmr04Tpld&YiMGJ6dE=IGu<Al;IAh=<+i5j*Af6|8V9Bt$jLhPA-N;G~EB!qmi(U2wo%QEmX1kaB;9%^4TLFr^Y^oYAd-qyjTKPO-m<{B1-bpxPK@cySq4oh@Uf#3)nH7ISO+<RD`7$fZbB7))Z)366ps?GSu2-@z0(6_JHB>%HJZgch|LC+!WPJh{l<-oU`cvV|?bf*M6NSUy`NCxtx-({pJ<TcY@&ERCserx!v{BLUH&4MbDp^|7bLZM@3D<O-sEWrjx0%+=*%%ZGRjGG-%9y&wGL=D#yPz&iet~vrOhXyKx=m#P?Mkj5RKBr4*pD|yPtS?x1P|+#WhI=))>nwp;z`$EPE57%bH1p!7#-f0Rqcg+5D25|s6{rir%Ahwf^UzK9g(~T8RFwsOOK%equRum0TII41JVJjIoJZ*Bv{v|#{CLqCq?F9fo>&zmWK@d{UxHiao%}BfQ1>&LvEu(t@;H74_ICk>6u}_squz<i9}oLjWOU1SH%KF?4-y`{Bt9~7y3Q==qjw{3QG}ai!S^E@*Kc8mg%kz{NQ=29{dP>dcmJ(oA{qkuq7VP^Rbz1(NoMX%~*n45}1+f>`^dez6iGwlwu=-$6kxx-4|h2BqXBH8Yj5&++}JH{2lV?=w+>fAY-^M7gIuT$i7HhRIsvaF9s?5mhH^g'
    b'{-~R>BN3T{jmO#?_q*d~;g-8Vd$pvTKqXgJg&>jyPE*Pn$*=!TIS|K{^+AXn;!QJW#idQ$1EhpZt|jc*N?LM;Gavd(zlbW8z3^Rsy_fBVY;rC72YKWBpnMzlY?EJ(bF;Vx%%jl-X+TvPQw|pWA_DBm-xi^PkKf}(DVbPQ`AZoCkHSBT^x^~-ckP}t#P#gLr)HJUO_;AZ3_8lu%*rzRt<y*v??A~#tpQ#IP9rp|!6jy1$VJnuh^XLLk(>hP$aa8y)Lrz&NYW3M*IB+LXvB^FVB07x<vVZiZ9mz0wFyN9vZYGG=Lfb)rdeO87wsT&nyRSOjz*SBC$cxpoBr0fAVHH=H<g3kv9X-irF(4t$##_qz3Y{i<lnMX%e__N$eP1UN>jrK>tWQ@y`*Zb*02HyYb*0OPMH17(9i+RJhDKgVh`^_V5ck>tEj!rNKV4~btSZ}9SPU5h+2GF-m4GJPFTy0yQTkQD+PBgU@;`OXnR@UlU~nQ@L9W0l-U~We$+_HG1cBweZP{w6N>m0*l~OmsO8^xnk$LH>08U6{49U{rux9LP3}fClg#4E!=@><zp0GXo~+TaOANv9NTt&Sp1;r6aK+?hK<i)>=JP`8;*S{8XHVdrK7VgHa?q+?!dHouR<^2M#WRh_ep1#oTcPtv$OjfbZGh~&U~!CRU$)B^OOjLFMb*{q%3oa1-D>1#PanzM%!|m!M~6)<P>ddGb?^^5EKksei@95p_%ahmMIyPvBAk15OX9H5>9PLfeBMn7%U1ZC*N=((A>X}1Y{r+-=2q?qRCrxnCPA(aUo)w6AG|Bz?}N0}ZR~(uobXi~nV*y}`XuzVgq5(4dap#a^LcOR{NOu&iHCt1O`VBr?v=8YNgHoOff5lp4PAPT^fuAEusS>6e+ipo8A)IKseV%5U}bYoZ3>#9-!rVj6=bMEIhQ)+MPMAlZv{3*{GgfKEx5Ts{2<RmHY8*{6BJE^Ke_;t7q?IoKJAddtxtKJ?`m!Ss^C+TVJ;CFOi#e<LMsERi>(oZLB9k3;in)GQS?)3yO-?Nn&>v*nDK*RxO<ijB|}FjtpLHi3vpt}6uT5_m@vj;;*U+60Oc=q`3m^<6tSGwgg9z#ISxmck_RSXm3ClgGdFVQG`>Qliwya4h4GIcLq4MfM4>2&5_WlH$W_(Cavr-S*T{NZ>O9g(qvz{PsD)Arz(7{JMeTU{o(pJs*<AgKY$oOOv=~Sf0Mk{B2c9ZOlHV=rk-JleG58=560K*8M!!z@R)xR;Oykz&SD9^*5^v_DRSZyfZttZn2GkN>#Jy1G^Ga`qC+QBmNz-_pK&!(y_CVYX&_g=_Jz$SW2pGI>h#M#+Ifxgtq^?IBEOm%+iDhq-PP~4sr75PKk<*s8njFhS#AyFuNL#?l#ElwVDaUn=9p9s{n8TUVZpEDK`}171M);WI4-Hp#VmlaoL->W^&9ZQrmew4VM<1EoLKnL9DR@r_vN;U2E>K=d(3F&M#kd6E3Ha~ATr4QnKSZmtar|2fU#hTSHyYUXdY2$DkuJ9KoT5@}@_)0qO(;t5#c8rLJC+}itfH_j+|3BVZ!N{@?;1+ytP-#H=)RPk>Luj@)3<|wJ6L{bI!@2v{WH?KD4QQaiu5!1Cx*8n@t9LL*B80IIJwTVJTP?h11a%*gcM}@Ewz;6=BjLM<6t8tMnCQ4oEm<>x(bvO^lBX1Z+0>IyxC~iv71(xXb?1u<zlq0f;WZ+mOcDwKs++N-u2Q=%u-TFoA_5pDwVjR05S+d&F?a!y+~4J)BQbb$LF{eKo7Rv**aOl!Tbl^=wNpvev?|gm=H3Z)ajHk@_i`f!=mtt@Srh)<SRZE+%Z*`P@EALhk___xKgT?2PKs>k%xRu@Tyr!c@ONWS2KGMX!f0-;qSIbyUFe81LTet@$tt%%0G_EGqWzNUlbZ_SI+R3Wg*%I4ecHe`~g$ODurW!A#i?C(=I;Ko~|QapLC@j>8B12tu-@UyKLB!L6Tq!#`kI7w5SkXGDF3yL2Ii#QcYOr_SbZ)-gY5yydxwF5F&Xc!qs}mZY`9J6wU$X#99TlXcaSM$Q>6D@gaX&EQe>{crT'
    b'UV=sE&!ijq>Lyfd&q;0~S~KXqj&8CWZTFF5(&7{gWoTafd9&AHrS6{7rWy3wIs<guyYfmWD_8B5UBvfCBd>+$Uju@G7(l6c*v{Gr;1)=_K_f>eFRi}?t?|0>;VsfI8mb-bc06QckRN5@+}UZDioQZ{`z!0jrhZS(JDV>-z_o={HaV^rM~K}GsXBsE^QEh9MW#8zTmBNSTd!!`mgMZf?t=qW`(@W2YlWW9p-*(ruu-KXjJbj!mfI)1H#323(~ZbrzXcdAfKwdI);X@>2WhK}K*=yJ%Mc1477%tl%~&KfojTis{{;RpS%v_>#1h8-!%9DBq2F~Xbfv}yGl+7?hS*>voH8jc@?QacWL6?qH7tFZr(M%my12<tk?VY`3fHF>?tl=P_(O0d=#Ct!@B?qT(y$?HGIPWW$hLK+3(Ie8{jRlzw}XDUPd!9}B3{h`BmDX#r$=YJW;?3%+0Hl+MqrEx`I4z$Wh>Q2TP`>dO3mRi0_GHCroGvbT1=?YgCqoHZ}#;JCg>N?f<%px;6Y4>=Z-$=1CG$4;4d6R1G2^uW<bEM;+@0R`s_QFYeK<uE5giUN+jDls13N2mFWX)U{Fx$~U6rR0pTPL|Kw$k5d{5^LOD2ZgWj;wm;S(Ta%oYs7!{LLZRl<Ld#EQ1}r?1lPltW!eW0U{|<zHwRT!Iv*7Q{0<thm4n|_^hVgm1-GFkc=+%V+%m4=Ww1x@k9|$j3z@l(ZBip`L8q51Qja(KX=Nn3f}Z!SWl~ht*`wUsXSg{%WMaY@1r{SM-S@)0L-ly{qmi*@m-{gD7r5Zwqv}!(r$@1{2Z7<;N!1@Q)q*^`;AYS(?>`${8AIgQpU_>0Q_s!k+-)>eA*|$JR9I|I>sJa(?jJ0^V4N7M-D)uGT=HKTA;fXqDEqPpu~_2DoG;dUhn%@(sCfH(oB`NELA6qF%aWXk5zvJO#kw4>YcsgDRG$CdUlVF9N$l0Fr-{-skqCGqPZ{y`9{=1l5K<gdNIs&?vB;o2)A$*iKWo~l+H&SO`98MVIV0}w+yMSKrdl%`+wqIh{kRpjxfgcxh*NIZRL_ZJ<{)AXWuTwqD*+)H}MC}tNY-m&%xrKYIn-jz{@#+1YC^2NIOiMUh1Fo_=gKq?sIX|;v~NXH%Qo}eLY_R{@>yOBoqSHL?1PET{zUFyPt5&Qj(5S`8;@z`J#$drn%;C<_0nXP;=*Y^Il0As4B?>)6I_YIkc|0Y_biVcFfFTVNn-Q6~{%XpW;=X5o^qq+4M0OvlO+87tWN2pvu&hC+Vbd%xb@*>l^7a8;%J&$5YL+%F$Jg=#I1B1rNMJW%O(v=V!YF50~mJgw@ug=gXFW8Q0rLK#*rpq~qi}&I`WySq<F{mTcmAeaba0%~7tRi7XLi#bJwv83;NvIlICv`wTAN#@R(FHzP6;1!hYk%7dx_^;7YPEq{>t^V^|~yxjE_JXIgQ>FDP$Tm&-XpVG_%VBOANTzYb0^kEDbH(bFGhVoggT)X+V@v6+JlN`>oLeGz*dCiL?js8$ED^Ctlj7=Tz{&_)P?BH8B_2+vfPxhc!vd+3?T{-ucs{uBof35`d_#={(k_mJ$;vamdIfh}H)!%uvH+k~g4PGZEdN)f2pu3`w>F@?&(!RuZ`cwnWshL;Nzm<j|Ogk+rtit1xg(ztnvO-V>R4VP!nS3a(7OxoQHRxZfd|`>iA;VV^2Qv_i_YsR42^yf{ifsV4$0DHku6?Gv$aQQ6!NQDTESTB2+V`4h6=hh{NMn_rdLtNodTe33sT&bceYyFVRd~o-fsRI*g*H8i50<K5&&#?~R6`A;(l$AiQ$I#EPr(V4u_fRl$`gGqw-ps=iVm(q!vs8nN{YSpe4ctXd(#;qKEy+m{7*`E;e|@yE^JR`>#zfDHAf`&gfrrlc6Gc8Hi$0$Gs^Hy4MLGK<((%IKxsegAimzVB-qN3$3bAyyD4$DC_;I2cj*Q>G@ngPU}eP%x%sXFm{_060+~<RGQy}bwLQN@YC2oq%4NbFC9b_QhE(YP{B491B|4!wLoc;C&*2zWpTOKFARF-y;p`3--(cVDi~%=u=olo8A*?umu~C^D+'
    b'#dl^vXIE`!YqM-quI;zJQe>T7;4NIwLEzo@Rw``S&?iyyuFg-!XjzwSL5TO>fU?1x~XVxp+dz^E1kuMqa%a)>R%OjP)HwJDwbVYQ#WWLSwKTtc37Tjr|?^cj>qQu3oF-&bhVMZvBa={NkXR|u*JeU@CNiUwVnHg7Hc?qemP)!ZGnJHE>>rFSY7KyZSgMy2yY3MRCzQB*f`5^i=CE!vodC6k3H!QQ%mIW-IjefYk>4sB+lQn+JZxtBUiW~MtL%&>?Z-EuByqmJ0OnP+81kAnSwqJtS@TwvI&>)H=j&yI7boW!m-(Pl%${_-C<0bH6S^w&KaVc%ouPh0H9u$%?NdsKL_T;4?=cNF&wu3sS51#bfIlRj{w_Z$kTRY|H}gwQZbYPE}Ql9KfdIPlFIF+s%4j&NFJSZ`vx+%#x%!=`npV{7OW&B&9FBRgP_{MbE954=(@md2LjY`_svU{#sQ0R&<F?!Nkk?>8CVkQ*%^<AkZ9j7+_Sd|e6@9YPtWt@)`dfCMoQr7dweM2hQc_wEd*BqpVk`%tjjho<MlL9U&R_Lf_SnM)?ZHEUi6Udy+&-q+G%99^vBrDq(DlQ&dWVvxKAC2D?DWdGFv24eOS0|h#D$RKhssj;}Lxj$=YeC4t7m(nBvD|TCQ%)&bC&NrY^Vh%k?jYk?x>6=WH>jscOv>j41n$?PTCg=h`vRo5T-SM&oe7)TXE8xIWpfp2st2+?QgVCHQZij-pf#>+F56@Ywk#vvl=^Pn!}7htz=m%vld(JD8vQ?VroE1L^_X<pf}{7KJYNHoA(g=xX2kh|vP*SXDAfbA6gLib)0ZEfhKvcz})*=b?4gJ+{U~QxJSkNpw4&cJpq+x366MuUdvIii-%>S92u?E)9m;Rg<uA->L$K3nMwN>*@1PY5t|whd;d%a9<TUwWGaZn|y9C@^OoQoKd9dD*{>Odo8hB{FBEVp{F9Q=7eD{IQr9_(I%y{_)zm_X7M+`e%?WaRxlerMF7DLK2u#Er}=eAP%(CNCnfLxb=0&~c}DM<<BfxlT11i=O#5O|7v6EA@l}OA9CTNe6shSvqQdHWto3$Goboe5slVaCty3X>2<w2LkU(Cm^h6`L%ZXrrgAL)~%e{}FcDC~Hsm-U~np(&9o|7|BeRCN$Y)_Ht9ynX&EdD@_X3JuBz5HgMbU7%!$iDBE6$oJqPpCLro0>^9C_`^NI#i%o%*TRkVU~bh(tnuTXNPE|4MMz;4ku2JiMohGRrPd#s~3zOjf7N-{S0B5G$$0%wgAmb@H^!BJ-iHs&%}li0bEca91%*F8MreS<Jzq<12(JrfW6)N`3wwguFHR~?<$!?x<>FklY5Jkg-3Da!oKC|n`=x4p%X|l;;GPURZdPXP*FTTMTuDIe;c`6$x*g%PEy}a;8JbGqH}eS`QQi<(w9y@i%+C|%MUG>v#;(rrCCqWd;}^!9(W@>l75}6+a$|J!6ASZ{vkilDOy3wo<xr1s{Wi3NR4w_EIy??O(w1=wfostdk-DBYQPROcgJIVwM`R10Qr*uDrYsqY6dPrLy)QIdBN&bvhK%9B9pN!6LKAJ%3mV+xX9w^JzfYRp7h9RZdxe&cA#EeVp-a2*=h$O8n<k5WGeRfKI;&X34ir}g`!S5%Rq8KF4Y3(PVd84cYH3Li~McQq&=gtxk$^jOS-YYaAE!{*H0;6!ZZAQ8^Jt0mq1n~-B3vP^g21-iGm{0+S8Kmr%SNP$ofL{;O67Y3me%y73g{aT?K?3k;L_2!=8hTPW8V#@%Sw{;i~dcLKjQgicBSq_<hB!JG_To(VM&pT0c&9`Ts^xvQp`C<)%=)b~<%Op9;>@pj{=MgnvyX*ME+TX|Y%w+YWUdPSu2^S99h)Z4Nbk5pN6*EK{cX8VdZ?+jBa@E*eNH_iEP2z&MjI4en%Ii?!zihA^`(6M4|Y0xdGOL2R`}|1&ru9aQ?$3W1@-OA3&ymz%N|?ujsnSO>#_MT?gEte>Fg8IeQ0lWuf!ng{2$4)8k*g5!X-4g!&%{LnbOtf4nxuYWMq{?+qLD0mq<5r5eOy}1bpwRtDqxe+%MJ4_iu0~hNW(keZ'
    b'<i#eRtywn&#LLgdyEjaU%2K>mEY;bEY_1+>{pns&?|H+0}rzm?eZh@W#oF>FNZf<<pJ*+U?bx9~&w4@`8YC2C~Gq?eucAO;B1$z6FLAsYdohmiwl_E#2-un(HQF$*#*dK5i@NQRj-(q?UjhLH>TV}5wu(~@UdAKAJa2A@e2RpyVTFq60^L0Ji+Uae9hn>SIE&MXTIv?4y=UK(0?m~NKvuC#|+;Bb%GF|(OdbR++hS#bkTNB~%&F-8yu=C{py^-8tj@d0vDlm5(&`KZO&aSA&&yNV>%hrOh7Zp&r&ctIhfQTkb9JFb*Iho<SmBWI`*r~KpJN)W;fEHp!>qhEG1ab-{pD&mWC4eb{;Jh7QfrJ6;JA5y%zGtpZmfS0p)ykBHw8_-CxUNCUkn5{g2Fu(&#AlyJT0~~nykW3Jo({QBZO!M5i;>Z}Oa(T0zuhFj)W7sim!x|s27qRWUpr@Ea!74T{lIL&RO@P_s<2)&GK5(q?Hf<+kQtYU1o}g{jWuI`6CVF%%qZBm$H~Y2BbA3^P>IvDqC1jP*H~@%&B`VP+xy32bCUcUFF={lgz!vE6cz4RP0-bO88JTN%`%vZhFomoVt+TKJfPMI2u1l^MsvQ(uoVJ`%<47mHBO<9=6>3<a-`SOuN@tPs{cm;A3CVHUIiD92=^O3vy9UiC*rJ2?i^{7n|qSP6}dPq+8;F!uap!Lt%eFwFZwLFt3RE8k%U+n`#HT5mEH+VOGFr51%C9*N07^FL&Ynn4)*MjN=i5)G>P$jez-Bo@}L^4s3&G*IxQzdv$crfEtE~v+TbIpeHKYenY?r-kskunMR}^_Or_)YPv+Jg5^tDTOi)HM<i&QdrIQ^Xys4RL17A$PNWga5ip_Q;i&Wx%ks@*M$04Xg^H85q0g&hWZDBDe5cK9-#_t3P{P9?*6oR0z8K+jsfy%=yQg=XpD-n*{K}N?O%(5-dkGfpVs*05t0Q}xRej|CzOi%`_{f8omA~*5cD&L_qDNgI(T*XY3#>`IQRoY;&2+K6n&35oxVz$|~daL(<Bkw#{>hksAyAr+)KSM)x5I(=6@Qo*^o387mu-vb1d{fe$)!qYlp!%2d{H-I}xB6tsD=nR^(I}_=(E;b#;@C=+CglE(Ns`N5&TtbtJTk`D;3M;EB)DCU3x-<LGi!0Q@E`+`J+Wv!#B(6uJv?OWK>etodT^^zIM|vMpUha<i}Xr#tEbh-ZEo@`qz^jYnSV-KtI$kQcT(c_!wh`iSSCNrn3#4i>}~+~mlg2bb`{}iU;y0TrH0E&wa*;ac1z^ng5%y~_fD@{v9$7p>}#elbHrld=moHmXfmJ_7It^0<9|Ua{OcRerbLt$K$=--WACwLjG)Usknt_8+jl*hm_c|ks#fdwKVI2;hunp-QK8g6PsLR)_fUzzZsLLxf^o5lR*6B+U+^Qa@+yaqmdQN|;~kN*c+bbM)`c~uL!o*87nIgD*0ifw^GN=^R)dK$O=M%IN-41)(J{Lw+#A!QC7veHzJvI9V%+hbgfb_QkS%H|BOXh5kWBYBoG?AmR0wh1Vb)E8<^6q!SA|CO0hgHrEw+Va8LUko4c(!>3^)RK1D&H&sUnSVB<Moc$<6s;8x^tj$<UM(_@!gHxV!Z2)pU7&i^Na%M8{dYLY<LNt&`7TWuEoB+DmJuEj-p31ZvMvx1hBQp}S<+4rkr1+lJ?><;3gqNZhP>>-=tt9ri(RLch^}(4KWp>MpQZ^ltaW5s#0YR|;q6`kuBeyM7^wJWUnM#!ao#D#mHE7J(bXVR)S^k&CHnqL;vpHR*|bof#X<*=cGW@7EQ8O@3U>@9~JRd_-9LU41;wHDpQ_*1UCAWqa^R{TpW>O*Q3g8$0f$OBa683ZN%sF1ef>InbsyXy%ROH6NS}-tZVz{lQ@W{IsMM_y>K{fg;a*{B+<#`2nlK2b|?<N6eTC4Ykq{GMmGRG*3N^xu<7!ZN9IDiEfqS(ao?9SY2DT!l<m3zRQ@rk+c~mQp<sMokMP=?+!JH=nu@-!UcxX-U7=qhYD66iw}Dy?z7T>miXY+o%hqx#pSoInxufQ4K(eJ14+}rl)S#~2~'
    b'?vw-_xjuwPkphW&T=aTqW49HlK^JqVhc|2!kOHwF$tvPLh3Y*R9cEyJ7^lGKF2jX5na$LNU$*m?|jpXoS$YvbX7|c3uy>)g|LO4-JvsFvmi20j&sqrPxHBSngb<ZC*@F4geq=xuk?3c_aC#+6%HB5FomE#Lo)P3STe0O#Smw#Aa7r0n44cYKYQ@f>sKNW^mZ&to#J#79+#`x^fCnJm(`=T6>{DrU@BGNP&eSt(aZDg3N9o+t4J6|0yx;<dhjfK!D3J{W?wj3>?Gj?_Jg(;Q<dr;qHMm=?z5`t>L2=qG{*c2r+s5ReNzzxvE*_`_;L}<gkK}&<dvwO{}+MH8nZeUlP=-98~Vc_ue}ntO;c0)Y@3|WvBP!m3N>wD;g)YV0vXaKczw&P;1ZPI<@ehCmR{qM!KHi1JtDFjLpEn7ey6sxExkdbQa_59}fVxYt03fBvMUh(RrhokE3F1?eHFKP+$h}jM0_)2nsgK*{X20MU6SL>mhHP4v5n^jIyeF*wWu~r@)-gFv*y9E}D6H3H?6t%Lu_<4QY4dGvDqN!@boAmsaFfrq$7%6`JX>H85K?he%u)QhT*PzI=qITi%uDA3$m%MMvu?A3A*gnac9p8KA?WxOs^(&(f_8x*XK@^}|$a_{$?)W&R%xN7PE(|AS53x8as&|B{t$d<}|)$J0;&!r4pdyVGvqG)oh*^~P3#Ucqw}kBUb8u0Rd?H87N3`&q!m>wsz1=IMy68#Vh5cgNx^T&1`HRz|4M9nh`4RAnp4wvELzK{qo}Bm!tQtu1^H0cwYa_fL=TD3<Ix6}R_C@D-O!F%I?Kbb$a)KVr;Pfhcne`kux3o{FHe(BTU|MxjV1-)vh2DndHP4?uQ!CsDlM)wm&=le=*lNkj~v$89ylq{X;k%mN#PN$+5tRTMkm8Js)M5Xw(O`IYRWIt1@CD&1R4PQ~N#wY0-NWQ)s6dy7eeW*e@D^MMX;OqEF>qsl3N=u3oVn@N`Vv`N{7he={>?O!AuE>&YTBXXBo^cJ<2CH^b1CZ9?EkLqLvnU*<<GOkn~te`@o_9(}W-^EVJCSIB4SIx-sAA<1<nbhcg2I4lA(Y+=8nwAz)iV)xf{fqIQSkj<L6hiV_nZfIELos;$&C`lhmSm*=e(%g7)}r8e%*9X~WMHttCuvIR=9)Cs=yA%JIV&WI3omqD78BXz9Qzt?PC=ldQ5+)`3Bo6ONUvWUu3q62PMX#|A7O^yxbFvd&&Yd#_PL;kJ8%vrpD`CSuY`i0cHPb3E}H$2d({0#bFK?x24zk5xcx4WS>$DMupeNV1_+C>k-K3!Y!i<@Tr>`i0uD-d8dYRso2NHow|wa}HjL^L-kUtpUC#5mN$ctM1$D39LaO4UPd9b5U|R`jMIWI=1oJF?6YbyJfleQ{!-Y)RSY)!zH`a~xDx<9C32w1Mr{&X>BDa|%SP%OT{H&LFBHZEYZZO124c^S)0kEmI67Zf;Uw$dfDDj(hQ=Q=$1`SM#3*w%sx5^=&0CD%K5xe7O!nA=sI1gZ)>l@U>A>Y}w(oF6IBe1$hyg=6m>C(Bp`#38Z0;<&`fax-CY=P4!p`KOOB7DDvN(WmuLMkld9^~gjD)57K<L;XvNnGtORIy8WFe%7?=3ofZ>XU!W{lvblFX8c-i5MXTS?3=TVv$#L;{0m433r7~2!eyjzMWPA@XnTqkfS`e#K^w(z-W75;5AJpgxjs@eLF0b;z4ykEt!R2J8*Z?;9Le6OcY%RPHe#MU%=1ik<d6}{3cIOb|at>FrW-li10eAztK7MLfftw@*c211cui|n3xx?MlE_-5<&wAwf-!v{n?zL(K+47pn0=ag!3K+Ow6T#&H^=Sgks_I^Zf^RIxRoLoQg24k8dU`E?A?W#_bGA_gD;Cto1w@&r90p=ZC$sbAB@$9}U7I18`?zT*cc)FB?g~1f*H*r|iIIrg4lTu$5pAiwcW+s0I>JhKX-iDuWKNs^N8tk9u^4J|v6n8I>~oD(>PUy;eXwPi0)KkKQfSM_bLI??I<2F7b9K6+;kw_zSV_$qQm5SKv4?>gm-D46vC45eUxgxfyJ$xj3l<O^ZJz'
    b'uIf47H{{VM`?mzM9(c@%^z8C7pjEIFijm)zOL;Z>c?<i&;BE(&Su#BWyMUtL;=CS=INw0D)mJ)wGM8)5FgW_(O0G7q$k0b5_!^$}dode!G<6p1qLB>ejykrdB{#_@o;EMn{Lu8;1s<;WnifiJBnp!$ny=N&18zYLKB58;LR!1QZW{PrO62VY(x-gv0FJ9cyu~}nj(#*$EQo!%DJ<@y8O$}o+>k7Ya>WYqGOd^j%V@e@Wi9^5@*~0^U|Kt6?6v}FCpOE<xv{FU;k1=h!k2gt_yT|#&5{s{ruT6JtRdVM+5wl43+mWGVY;jtS+ktEZL=DC0DMm>o(Ct<r7VZ+uyKt8@jLl;ReMl|B=onqug6rLMV}<NNda5N&lkDtXtYKwe1H(5(0xMYt>qpwj$wmqb1c$GPKfkPOg-%A`&v@8jk=(m<5VPFJ%(WAZsIcZzOZKIYHNe6dp|Ix;sfZ3hcWYdGOsq_K2$lq5{41{8mO)r4%g98(+FhXx<F7o=?ixUg(p%xWKYkfI6M=hdl}A<?FlS%oaHNv%$Q6?;hGbpSyCRK!rOAxnmI0<UaDgQr-Fgyn{52gqB-G90VcJ%)y&R$s7B_F{s6Kic(PU5Cq#GcWlXJ79jik|oeMO;#^@>Q9fH@8ak&~XQXUVf!sod>iU8cQA&AcqvT@lvf@Bnhnl1}rBA9lmRxu<k*4hO#g--z!{nRYv<!+r6$RE^!001iRlhcfi8zo%i?qh8T&a)KbzWAtKKVk3H4NnMsShvA41Wv-BcWrUAo4#H0RG`k=8^)UdXaXU9ppNSNOg0P~pz7!SwpbMHVYv6JbwPj&Oq29o&RAoaWLt<HZQtaiF)KKa(>b^|#$wx0i5%S>8loYy;=<6#psSkDrlx)xdxhn>51Eq)*DSItpZrM%6K56`JYtuc3lt)x`}nDu+kVYMf_oNs*Ebpvf^?(cKf&F;pR$yCE34$`s6%9hq@w+qDy7T#3)<H`mNzKBRyR>7ml+AypHs#QpunAqd$<7aMYl%sUDHbD3%R!FJcQ%~w_mOL4h0x*xyZoV>B;li==NvE>dfRSY&-zPF?#P-`{pi2d=#Q#nTpT3IXDddYps_J=3^#s-Fb248h|T^`%eDuZB-O*zvN>>+mS7jAAw>w2hmC)DJpeg7-pFasEC=Ca56q(-{xDYr?YUxmt10<R$9m~o|Tt4+riZ4`^BwGSX!0a>^Z;1t5iio2lSkVm2**U-Lg(U{;LEcJ}nXS`lKX=J~wG^CfMb!cxt$(y=!84YeQnK!MY`9Z!=8i+7J3XBb5^h=ep0Sm`AJ1B%&3=t*s!y_FM9pa)efD5psq54n<jK1!Lg#SS!p^hviO0G=(ii$1en3M3{MtUJ6&T*AVvsyu!`QoWtbskZ&`ay(Iv3yeI<)?*@D9)4E&Ag)B(}ybW(fdbMeDGk)19`1JUrn_+y-2~!<qBR7gJH9#gg66Ps&%L83UfDWQ^2@>qUYT^BRZxJI_m{f_!n3;%MXATh6<AD<Cu9VgY^hge-YIn8Gpzl%YrO>wRh>Z`mj64EI0-v(=qVdta2$A!xu$epTC7CI>v9+M$+}fhO#a9Ck$jl<itx5$`rlawBAtW@D(IDE`NRC25ZRSk$J;XMvbm~LDAG7+m%RPT7Yb@I#XKs0}YG0MyZxqNE`BnLeTu3t=`Qb*md-Db;Aj%p(Z~WQX8<vNl_TW?H-fw8Zt;+gjgX9&-8EZ-t)eFJl%>-wEod%YDfZLq)YGf1imMxu0GVK+=7>fv;VJ<RefB-K-hxp8n|07~F)XP$x*&yIFk&lZFbLvS@J#tOX7unb^8nyj=g5!*jIVzt*vB%M9qWKXm#mZuuJ;){6g(n@*lL4xTKD)%&PQ})E%uxm_lgzQqten-rFv8IgFtgikHGurP%tbO^6%#ZEr$t_sG<V`#UI@EWlc9=3F?ex_5JhQ;pypk5y7YfW0;Jc1zJ~c@Zyx879JeN0*iS5NlL$D!E+>ZvUI*;UNH%jZ-n8qZ^_MjJw`VVtFYylHul})jukh)S$~;)-@$|J)Nau1=<B<mA*Ea=mx2+5m;i6l+LXJqe=W*yWk)x6*usz'
    b'=I#i<lY-LRvDYCn)xEQOd=#o}dE@WAH6L;?gKp9hd{F<d)794h6q<rF(Xtw=DrJmC@+qd|=>@w46F<TDMB8%F&#{uP3S3{no{gT7#*f>@`X?H)`+AJS_|v3j1>kf0FDcqb-?no1U`mp=Axtw;B>XD678B1MSQ>E@#(Rh)TyZNxV4K8a@f$O=3m8>L!%|M)H;o{-L;Dmd5P-kdxDF=MiEdwF)_m8#g9_af+$iP9?(1wQe2>dj@~K0n0a3TYO<WvWuVF5Kaqnr^_X_IRYyj-x^bik5A_w2)9`ytFi#Rb^Kp*@;)Z($Ho)z_U62a>BiBc-6GreRmSBx{a6+O@_G-YAuSC)Emt*y(1B0<RLB2<RBbuO7$Sen%R;aXQIrC^{V`)h>}I7BE<Oz`F=efp;Hfg)=>|Tc{Guueyk4^Ey_}dJx-PH^RuwIIW-<d+7LhJM3fF%V|x;<SB;=3qlKa+LX$Zod#laYruW!?LA;N+06Waqs#|<v5T#n?#O)|YkD|!E-F)s!XI3_Kz{2?VZt6{}VpQAS47WJeq%B`*UFtJDl{VaK$lDQ6rDT$de@*pZD3wH;>Tw^%BEdc@ZPq8Whec>Sdm~bf&cV{&2;gUh^^xKjBM$>BqZ4Qf^D$riJKxVoVVxES`Ic1^+8g`%iR3EJ5wumbH!jzi!)e3&Uf`Sg>EjYD*|IIhTEpI+i4s~f_<ln-S1O)~2$14~%6Jo6Xc^Lej`bZ|E?f}95`wyemH0X!)rFn-2BGyN?q@gs4q9lUxHI*cO&~R%TnKJUL$-x_>VVA!l$#&Ip=bp`?Y1Ud4F$YqHgQ)ubCZI8S<3PYq}`G2asgcix-COP8eRb|Wpo>ZAzXDtPXhTpt5;Z~^yRUD{ZSO>^0uKrF@wFJY#^lpAfiF=9_BYl4)$$Yt0bR|R!}L^rU7BrA`gklYgqEcM_9CS6j~D%_+1?}k&XIaHyL(KIWrvOPX842ui{L42*1Px0|m1cG4Jw;k=+oORLAuj)I*NZd?%gG_0%3{X{?k!LQF~IPn&)LGEQtZ-(2-t+Wm66J4P;Cz9$T1zkIl*;L2yF(ml*acsA9OswkMXLPTKWwx5k;S)D<d4NCVzPYjdK*4I2E)HV64`SpV}s`1k|xA-#tq^oEZH+`wi$8_bCzeBp8G8o6nP3ZakMqZd$>p^lLKTnYD|8KYa_k7VS--cmz@Fm)vUI^Mqfvq9FzX7-JaoIXYx!>Xo7>Hcm)?%B%qbs3SWS*Nc2>Dl2C6w*1hAxBKH+$KtSrUCE4t0CxGe=Y=*V0oA72#gFjp&oUG9?L64occmla~@L^CuBO!Wm=CIvf6IIz>bOOt>4_9Y?tFNg!J@To{Mu-2~VX)>~^n)op{22Vnfk^Q=~#WXm-MpjdHTNX#u(%C~193?pwnE^Z%`akA$V1hFUYF2>wz#*S(7J+r%m%#x)vDDj({ev!$>6zu?=a1@Aq(7#*QU4B7z1jZx2(eysH<X)F0+3}~s{0AtbaYSIUdKHCQSCKCm2?32p|Cd$U;4~EzrNQH|zKiA#DFnbiDq0X&wg8ny?XGL>t-}sB41c(t6So{ro6?N4j9T0qFmbVX!2|P;njSr)JBX!z{n>fULEkx^)!y3mk$otc!~XWY=B)BNt&TE9f<b9U4q&H7x)x}W0<dNN=AD`8PNUI67lQA*W0n=zDO`L3gqRi%T{<_f%{|gd3=SmT*2FPvyCtMJ6pjxi#*(Fp#d187#5^cf#QDkp4oAKNX0G3@uwvT(Fp%`pV7a&(S)<h@h(i@mCZSC}h1?w=ybBtTFu1Z0NM@=R`Dd`<E!=2Ss|V>vf4Kww>}?>T?_5c5qk5j7oL%2C_TX9%e{A<9W76F~un8>H#=3B*I2A}@Fos3l5)g%8gsH#v*gVBxVrIgevh^K!N270_yZw5}+9b>ybG8{-cg~=KE7C2RmqAo%;BCu$<BCf2aZ!x3H$Da<hs)I3YEB2r4_~ONn<0LAV=o<mNR}A?)#g1{Sc22kI&@Q&t>lFv_|=lDhl*6NIF{vp<Wz6p&HpZ?J03#<!lNXvSX1$6J`)X~jeeudm-;C6JsG;t$}?q79bS5^&'
    b'kMah3IdX1Eq4ZATs>tvLXQNz`MHleF){KRR1+;Jg}xV<39a(9Ofva8RlJ2VoN!c4%%MGy|Djz8^D;2T?_x=e=WN+nB=G&a(rWl2Y3<~sWa)N<2;O7sxOtE~EVD7u=@O8U*s2$`O$|p3m=0)%NM>Hl94!J5GoCBCTaM}YTP;Yx)v#~Nu&$IJkF1l1VRwK5<@~%itwVzhMqf(%rA!jlJC_WW0T!U^^sWXLYl%`dw!b~Sf&KuW4$TV51jj`g`zUKHHHKfoxt=hE?W{1cUiG1ky3S{tfPRYWz)(BRZ4IK;e1&C@2isNRfQ{yWEDQ75URZ3U&{+GBGlR!$;LlXYM6v2bhrhx0^W;T(D<ekll1s|WIDte|gzG1Rk3e_$Fj^JAcvIX$ZWPZl32SvHI+D|+Sy<Ta6qBP|iS3Csn;QEoM<AH<iFt9R4%uFioT=K+<JnH$nzjPyzpt6nBll&csbo))(CXxJ3)8K<Xl?m}H!+);YY5<On!XkJZ+JC^q^s+Q*ImKWv8^jnx7%STUQ{eM=Q%RMMc{zJY3O&*ppn~+RIoUS`$7Yhgm8vb?x`EgkuXGUnL>Pg@=5<9L3ZI#_XS}oU9x&Mq8EI2SiEpL2HL%K|8IG{TeBW~-gtWtqJ@&C@qR^N+|9w^5NN$5Y2>acvXN<u^wqf4foTPR@U6R8l55lhx7h^6;^MC2kgyGTpq<NA`Kupq5ZfhJDRn#2YGmoQ6~8uBsq3AI)$ixO;Rm|~f;)m*;^PiuEJ?w+HfH5$eJYrFowl=V2}s)Q+<F&aq85qN@bf@>cp^+@v0PPyrEH|<qZjF!=luSfa=1nOAe)qKPCybiX3W>TDH8u05c`LiM+ldjY;xOC+XuLQtPk24XS;rJkgv!mF>=u>haV$RBWuSc$)3k-EA^`hz1PHlO}Y`orf`<PoaqCF$V3qEB2b9*R9WI-!=%QIO9>y3zd(dL9HhGytIAR(HdOXncprvHpyWlWk~e(dwTe}A@jJykJiH}KGsEoqt$S=N<({#{j}wzeqEb|`Smm&6_4t(G=JkOK&*r4UWbvNL$lE^5tyDv#oXZ;hqdbLW3RP~5DCS{@9rgi7nWCf`q&-%HODV&BlU$cwrUE_2&6=Z|`xy*s;)~+te7OjRZA{|5Q1pF`fevRv_Yuf<G0m2IH?xTQFL&~-p=t*`=6LC#6u{l?fX;?_a{%jiN&uc;H)2^CmP%as9KWc)xqA&r&8MC2AecYZ!bo6F{??giKYn_4d9W~+^EBJcCofu9vfmp{J48}qEgLPM3H}A{Ef2%9@Kvf3qF$f$h}f^B4{d!VR%e1xH!g3C9Kk&}1n>V;^{aK~7{RQpLV&^%*WSj$gPyBe@Ysq&4nQeRb?6RV)`XKBlqjx|DqB^aQ3~Ge=`sU!a(iYyM}3p}%2Eeuzr|96oy0*x^VU(GQP$9mq<hz=*D27ZsP`{JU!DDemJ|l50^93t%nzyZxhp=kIIMrCfdIrC4`a4}Nyz(rWgFjxJ;Rqm#=vXsU@y<AQk9Yrv|RBp%J4lx|C{aauh}%5QKD*6Mb=c*^FItk4v6K$Yu*f^&c!gsQA|!uaWVrz{xzWAXAMe-JBmLfq&_bZuL9bh0U7D8`FFV(v4^wjgR0xEPd;TF?^lq6Tt;H9l%opbyvL1I7<G_JE7rs7n-H-Ew8Zfd=SYMoz!ByZP@i7n8&7bRCm|L*OY@B{8>yA$olCN)?rU{6t;A;9^YEB2;NH`X6Z&-enu`K`JI8(ZRbLc~b1fWssmE4rfEO+dH+7Qrmd7K>?czzM-qZOkBJNV=fMgtj)9NBto|8jML0-?|A{8SZ<g~e|^*U4j92-CwNU=e~q8u^cmBlfCs8obGb@t5&Ss)&i@5!Kdd}h&#5kL%B5!?@S=7aOjwW>)XL7`O^ZONS@IhOaOFe{3@9?xYFF9PPE^4)N986O8JGDf=hpgRLwri0K!714axQWXo%XNu9ZY@!5;R=)l+m%A?6W%|xni=%h1pv3fkwJsVTAa?#DLeWM8rb$Ub@AHhk<?)<w`VfviOoLdBlOrfWA|Ch@iyi?C)1o>~S8iEp26B}^#%E>{1|B5eXZPa'
    b'J5<07w$U`-&E`lZ|Kt#$qb#lo|NTJ;%F;{)V3bYwX50Jvl0O860BEhFAz?lTDDo$89ncN<`OzOWYEyc@n+W;xfsVCOg$(#iuk4i)<-3S_BJvokwn#kB%d%_?jHYzf2bj+1K?SI+YNgIf3mdsvbX)^l=pbNd2*A@B{$|1532vSZ5UKR{47-w=*hTV$V2e2p<T_oetWa{X)Y>Z=&_#(5(cXx0$ExAS^)GQf8slSC3fDxd_b!dI={a9IGYf|b_)OuJmo~D{UueY%CtM8%TX6pvv+SHN$VukN=5c8uXh{euHco%PiNC7TJRdO}T1v+g*wt9$Td_T}prM2L}PTyD<x2+TSa6<0Z1iI5PPiL{}@SESPoc8PZ)i8RsSt;mmBVt|QaFPz?>$}w5?4P<cs%AYz;|@-<C9+b#A%$PjqqMsP&#6P+f=xp<?U#bmRep1>-cAiHDPZ{RR!lLHqRsB++y}$W{Ny7+m1thG*6SR3Z|$sh;QR2~6j(O7+Aavy1M+&(S}_!jYCbGp)dI_tj!K|m39b!p--i4T0h;=*img|Q-=y#gPTJcwN_gg-Hm=*)u~<iC@w|bGTp=7c(DmL!bz~=v6RwFkqsrm8bRNq*2Uz2DmMBrQ1e%dr@B<X08lmp2x2!zi<07&o@)P7TCu572T|7PTT<2%&DP9>Ba<!KW^4ha23Mx%OJbGKT__FzT_P|7p6xqX=f9f-A9oFaLv9QX2u29zN;L)aixo*`a%Z!0_@YSY7ysp2R4v0rQ^FXFZe@7L(j<F&MpH-xJj)0Pu2Q4?ah4>wvK7Q>UsB;ZGwz<fY^HlTp29tYU>PR#T+uojxEF%M<Vt;PLfbR?I#G>alk)8uS|2*9Xz2p~!M;_itbsVE`Q->IHB0`P_@850>JoT(76;r15UIc8k^Ok4yj@Q`e)3iotk7!_Asg*rl+CfRBTRcV6Keisv_Ldd)!4M?%cKPsFQ+^?Ow~=Hva48#nl&-6s=Q%0%Xl&dA-opjL^?>q(Vr|{|)rnAB)I*uV86T6ZwoD;|S>hMH>$o~>Zwg@tg>z+%B%s{esUG;{Pr_F-zTKHi|2RC02aI0kkB6<p%zUMMVi=refl?B7Os@8<7&P9cGu2)PWc3wx7&jQDS@vt53?Lm(F6R~#X_ZJJ#{A8-4eVyQS^=_JcsWwPJ@f|vRO3p}FLDTOQ$G+JN*M3Zs<{jCTi2-$lY)PYN=YI8s8DgF*%bMPS`b4nq6y3_Wri`e;ysH=H<$=-7W1<`i(h69y;bf?q?2-7#rfz9E%M$!gSt(6W>E-{Kvry5p`FaLnS!y8CG&I=fX!c45l$1ANPm<P7+%x7(V>ud#c}H-1tL}iNQ8D1=FRphz#YSkTA|ubZl4551%`WqbPbE$>%{L^#)QO{tH%*xfgukIpmvgsumbbdw(RUci<Rm$%(JS{m=sJqGA;<FH)XIdEV!}m_g~Hno^Wl5A!7N#Eh(0Lv(Ahk&3;qD^~(}`$eNOrjmsW|IX!PYAs9bjWiZ8Hn~u5l)-01?h*{j$LFNLMYy68K!2POL3J`;Y2#eKW{r7{X-N~q&x8#5ndNc#px0TgScp~scFRl0$w3EBU$hVJp1KI55YMNsj(qwUHEhG+gTUz}U6GB%w?!k+-mUND_y={VOoe1d4+f`7i`5a+=?DUP}ikj`<@oz)*f++Wg4oV@MX?CxEAn1r`gyT^vCGvGtF_!{V9TX`p$^-yIXukyhfq-O;X_oCmU}f&mvD-&Sr-zw&z|7S2DrF19GfXoQ^!+Do>H-n!q$oDVY;H;K4}7}{WM<lmI-wP4#`6!^p|RvP`bQ)qVBYC8F!O2gTcI>o%!JnCAsou>KzooD2l%P-Z~U^W-PPdp$Bze(y5U$DvoaTpe<UybbE4Y7pcvxTMq^(uDj=@3_W$Mrj|$l_S@K>uYPdioO)Fbj45@^1?}$Dw0a&pjps0etVc>usH|3Etf?uMJQm>@;%qHi)CVE=Mm8<vbak6JmVR)-i7fF*BHn5mL+X<+kc=gsi1^iHTl3q!Xmg%}2z5^WP<4?9s^0<YMTDv9SDPsote_B{0=rhZE>S_j-VaXrl3br1h6c'
    b'B-+kdL3Q4wiVBUp$p`+uHWpK>^X_bHIZUD<`}pw)xlCqHN#A1SKA&4HExo4+ZmdNd)Tod<~HxfMVK6i+C5Xd+%mBNsUfU-{lSbnWg8)Npt!Cr97?v;@6%}OVa-lN8{Q?2e81R)Z^0x94e%F8BSj+DJ~(gT!-=d!ttDVkaPtzrg^@w|8-xSNB>ZCTS4J;+I?BPXfR^A!di&KEL3$O#TNNa-@s&{bzmaG-0;ckE6TkRNSueel*veerau3o4s2piiYIghd{%ppixrI0qRV^QZo<2hb-VD%QM=KR86m&Raw$X}u~+h5`8AZ8JxMN<#+8v)Z)v8H4}7yi7$?VkO?a=>n0xesX|SBCRxC7>qw0Qlfyu|Ot*=wsyVcT>*AwbFAaqH0%vweut5=yA*5e4~MR*)r(Zh#i-O(NR?r4<E<hW9$0K#O>xHHZx-X$4pRVb`M`a*W2kMdwZgeh62T$)Kfr!KMpS`b|<)<*FPsXt--)n9w5Q5N=!>%|ran7oD!+F;?0kC{$wC|x((fwv2M)6~@CRK(!$Cp%h_>|75$+y|bbQAg3Lj9H|wjna$0^>Wr-)0}B?HG?u3-DXl<`eadyGS*rtvC&=8<#$(}+hmsB2Y(-2Myw~(SpNp5+lS2P%F%4qzU#wiE`zMT5-CsEP;3CleL%BSuudj9^B`i_{ZF&O5#4}dLg_fF&mu1j$@GUA3Q)!qK2Wl_Anx|RE)CF#ft>!seVd?loC3$xVDW!#J$E*oTHZ6UnD;RxY;>$<&O3ZQsyURO%_7aPgX|-?^O!w}nuggJ2UuyGF0~gS%d^gx@}}(b;#&=<6vFccDUvelcuqu0(^jjzTDr(sQ^)~&H9;W3CSa#r*l!(2BFQB9WJyH0*qsO~-L6A>f_Im~!Z|)dpzjFM;-Jh8pMn5FrzXFf$(xJ)&PioWHPk0<_|L-j6{V<o$z9KemHre^0qq)xJc-QF$NXiJ1WPK;N^lU9TKS1oWc2u?YZEYgUZ(d{k?SjO{>99-C4(&X9o4hwZXou}8p5h;(xM3?3_}JbF>uX1k*e!pAx~4)7*;@+&0qF%CujcD3KHT%NbdN0W=Jw)D>6;7ffu(P_%WsQ&;L(;E=qM0<};e2q)R7?0xB_LRiwl1aL6c}#L+`>g+8<pUs@r(&4WzX-j(vgPb?#|1_g=alH|2XUjg!Z@`EQg?a6yQK|TpNZ_#<(@E?4|PXpv-dyz%x)TaK;m#2FZ)vzxlu*Yr*f-XTG-DO>>zqE%u0{2BQ2_yAP5jcz<-LDVB?Z<asU!_Ve_0-SQ7$2=LW)s8U8`h1(_&&a{`@6mwj%E$9WNtag?&d9s$PrpMUwRTbY1BuLB`<C(IJ4|Wc^vj6tRS3Tw4Kh*Pc@C;FgrLXjp0|%xRMN1Snt!h)$ERaTm-5-L1fx`-A7AWTJk}^^o~C{y?!}E8ORXH^PrWSg;5gX;&qglP_%zj9i~oyi-E{d-0mX3y1!I7e(a16j@am=Q2;(_l0VSE@~hjXDA&^q<igp2oQ3~mZ<iAX(WAv1HZ9Z7KQzRRy~NeZ3R4RIc+XbNW48=L<zVo3SPEGNH3ZKXJ3YnnG<x<sy*vv#q9g?p!Sg{+sIY=dvcnCbDSv+?*nOR$c{qq1%vWw<0Gw8F30A?sX^gi3K@iqYDdeUDdIVsWdWe66xZsYy?FPXZEhjtVY&1Po@)&cYA2XnE9K>SL&8(aASQ*RPqJg3Pp1|)nzr$O^j;VB3+1v|2UCc)hN?=<QZ7C6h+rM_=js?&OMy_x9EAdSZBp&)_GRf}K6~Uh)`RGG(U5_;s%+x$0#6#UOc7aLR3cEHlLgvLYH7t69R?6wHGS)j3i(7>e#ml;`7qy601_nn~{~F+}iJ3C!!s%sCtxdCIVvh>JC6N(@3xvP<zg8;$M<V!}>ZXN7v=Sn^qeARXlu#f&$&(gGu^j=$G&=L~zclqNz;~4IAwoiIIT<<b7=x!nU!Q;GAKbU*WGbk&I%G@oIUn`=g)cc2b9X4LSc0pPF=A7-Y_wVBD{IvHcos$W!^Aq6JW#JeH)$s6Mhv*R6TWRMZFN;kmAHX(t&9Kq9*0AT;HYIr;vH+W'
    b'u;rYTb~2%OW_f6-(T}2lE(xThZT$c)X81FURI+rOA`*a)R7092U`5ybULY^HWxX3@-w5v)<*Zyfa|(8e89N?S@C-!oGcq8|kWk(@%-<-`6pU;UUDs)VqA+g2)EO0{?|9*x*l5ZzglT*f7n`Zgwkk(<(>9Q@Z#*qdmUs^f^m(y9a(>=0ddfogQ*zm@_5pwf`3}s~C~&81g;{a!YHh(~-qn0|rvCFwGV@Clm0{i}Ku1<)1~DBukOq<%h8Uq%DW9-NNot#y!NhXZx&460FPL8|Q>UItN6MTb|Iri&Bd|uuG@t3wVxlIP?|b<LQ*KKUWamT3b*(}Aj74DYLu|oro+Uq${|N5jJd)P-leB-pW43MTiC5q34O%?1JPCnq6M>g}gXVI>$94v0B1lMkiHQ=@cVi$P6l$^8gxg?7-}sM+-~JX$Z-|@~E(ceOB%$Ad7<-$xA;Ga2ay7OHeEjzOxp1{M?oj?A-oHQ2efH8X(LKM(6r(}{0^P;%Mjqf2i%V3lL#>*!)h|X!1R&GTQN!vc?GO66SV#7Nfr0A5Z;W6?X^msza;9WPw2`2z{#eDXpk|^9H4R+=$~VJ$0z-*GpaBw_+f9s|jLIeY36gp9Izes11`r~80SUl_UoP;8t=<QwhLDd2qQJ2T-hon!4`yTOKo{IBI_kmYO~u^J<y<gdm<{ai68qbnkq6B?GjZw_bFO}@BOz2)0id~-%}|BLhBpnqO^~2$Q9>~ygNp&|U9-Gje0DB0i6-iJmQcF$qy;0hT1tOq&8+)CzZil}B{cA;4Ke*;#)9N88RkVg@zM!8xwUu8Ren32hQYVc$9iL8_z8BT7&I7^i=2>**+`h{t*fc%Hw-Cgk1C*SJP?O2_GM7H!T3O>6>B(b#G>Ux3eCTHF>u-g|EMjlko@jjXKBWBc6F1kXhsJf7e@|zhxGY3i|9>lQok{ef@9uUAYVEEMna{t8B6)o)O4<vmJfOO&i-zQf`5?(h4E*)=uV4zbarWo&G~Vo*8~94Sh<_nv*nW9vVqJTfFvYkpSk{aT3mu6cuWjD0DRUmdDG7xh2_zX!=AYF7IIdex})tyISt*k{9-Fa!n6ejp6^d-`$k!a>P7B~q@zqr`=V>%bPW-_$I}R}&p=|xIU(6^t%?GEEp3t^2M%tAz|WD#vo8=ZJ;=S5qo4Yo+ET7~f%iwjU|W{XNB%p2)Ek{mcsYn@SX=y!43A?i)N&~9TFE-x<8>DOSr<dVjF6cZc~0vb#7CLcL#gv=(dCQ*;d77O|MK92kLm;`x>eq+NVfESa!!)8VnY$n|J|qS(q$?Z@2#X?6tTG<gEuM75x05k(r<h45hehOs`>toER5n=BIO&S+^#?<p&Fln-^aR60xwF)=G;8-6dD`qVGAK%V)j=M6N7AuQ65OMIqf{9*!aZIeDwoxSUuvsfP0(2_?O;X2O}{CnL}-&k^SOrYJ$=;HPvTO*s+B4R%_<rwb#;js}$3I?Nos6b;s0Un0w0J^wh!7>|X;m_EujWJ(`IYZQbWP;+l@h|B_|IGTk6cpN<TGjk>`2oEiwhF-6Z2m5uK9Ux!aCv=CY%<p&0a{jj*GMcNwUYzpw7f}E$)1mr!znI9tEw$34~sx{Jqzg5B7*xe96?C9I6M8293)B^<jA-k}H27Q#RG;jYjC#NV=M(svrnd?xAIfaLv+ROTBv<)R>e!_A)FjP7>TDF*89A!9{Z=xsTbc?%nyB3m(1IvTi<`o@+-T5M@9Q`J5Wra=9TQmgdUB~r{h?Xd2%x?=ZNw?tOfkM!nrl=|oju~`a6}w22E_X<1q+VtzDUl(E7|k8Ko$&8~dzptF+xk+O^)kVLNag-=!*e#NYDbDwoK#qKzF~G7{5gvNR+fs?y4CBZiwk9;uHYIV2JOVMEgU%dO<8|TO&({oc(xUyxHskJA7FzeiBv)WG;R0m_&p{806W4i108jXuQMFQXE8FUNXdv*bHAo=SiP~j%<HZ^7Q2E!UU0+V*qOje5>z)#RLSjwSF@1*Y_^1M3Cru)W4T4rfA0qZw%YmZJQB;C@%Q{-dDJOFGPm3R?8a0Rm{}E+r+RL#sKibP47oezUM7'
    b'<Xi2P75)feQ^Nca*;k+EGQ%FCTd<C-aCY$YI}9yCj1ojD(KZlNgkc3e{0AD5iG{~jQN-y2mR`rt4Ml74pQY~1>t#xwV~i<_t)CKKZ{{I^WwU?RsQUU`vT2(D{u=U50uW`or1MeyF&=J=zniZ)z<Lyrb~V{sIMadQS4B?2t_Q1L|m05Ye(3A7Qeaujjnofg@|qRxkP*_Fk)CS*@Z%=*0t``!u3N++wu7KkC(!AGWlKAH~MIsJEtXvGtpZI~MPx<xAAYx{_CKju5a<z%2YJ$1jWa(qT}6ZKH<n;BW(=Aa=Xo!2_&pbZOSnc%i!VIUDwluI2|boaOs62*)wnJ+aD(xX87kr=%KO_mG7xlg$hJ37AG|C1N1H%e(;9id{^mM-KJ`F=&svWFkj(uX&2<gk{!XuPqEv`Ls_5Kgb6dT(8f@V=xt$TZ%NcVoU#oRIklGpd<`*mw#jK>ZN2(tyjJX>FyS$1p-*O^M1-+Fml?JPUZ`b2v!cGh)UDd&fV=4*Y^$iRkoXR1&&QKOJis`w{|tGavWg&kPouGLJ@p&0?aiXdXfi0io~yB8%LX#qq3zqZN&t4Pzx*&Ie$cE$o@ZkR!J$5yMu&K#>(<f2autKm;Ukv}4$84fSO!?j2#l+G8rymYpqlzO%ifQiiL8{dp7lUGw$>)b!Vp7cVRYjkQc@3D3=|QQk4_$2F;eM1CC=q<!R%aI`SJ!p;j3+J@~s$pA;Lt4*5JUt?q8I7|Y>_@Hp=ExipI4Q%O(84q-(?2Usq+_vU+_mL8^h-<xDsqM;l)G~0dt;-c5$tlGN+^`@TzL0%MJCJ7dut&Ipt>6W@`rjm!wrUkM6R7P%6I=fB6%?rtUec+y8*Xh|@roVbtVvGR+5d8rG*8<QOB!FcqcMk;^@j}BY%_!gGBHX^N4qhAxNd9#|5QHB-)Y`D-7-nt67llla?N4NgmMQ6wcmJ9pOY5%>GjJ54TPAoX?;4T#Fz5hszHv?74%2_jIze*Z1tO5C~>F20Ad1LT#VE)Y9!EZ#D)2-$Sw#|>Pm!>y=RoXuL#)0xu`yVs(-uCTJ!&E10E)S5wo_(k*^X`R9I@&H;&NswRHa;jsuY1z)iA(2>j|;MUocJ){wi;3^*$lIX@$YWt&DK)qLBzcK4%&4V}ul&V(AU)}{Aq`+M2(?z(!_WXfKdi^LrC;TCN>COi>e_vMm^3T~z@5R2k?x}dzwPOL4|)$ye6cRcoIifCRkmLs8#<l`hvvWhhlIok5M<|h3QjDP}RJGE8Hp1-`gB3{RPor3*)oxvSJ`1eWka?<x!>W?H;vUsC(J{^_O*A?Fz5~<Mxiy)PfBg`920wRgGRU*3UtE5(_b-}*3{+9El;=3f3<f~&t4bGx}QH^4aL~er9vP_Z$!&+F(4?g-O|1jwyg0{KEUwfhe)QCsanX%vz%#{`C*izdhY`3c}qp(1aoAo30TsO}<ws>M|9g~}lNPY*A{d){D!!njnrOsAkjFU~=LZE-g_h8CBZrtVnI{B>V(sP`yRx%K01cY>oR;WF3PD2!HhA!jvj635pXkP%mI#YXA?|5bGZQum}0ZL@}{|}iZ?cafc?~PzDAMKTR+*voD3ctf#UP!7^4*+vaf}sgCO&>j+b%>i8*y9ZaZ&)!Xex0S+4V3+A1>=O#j3Wh8PF-b`cf%dtodB*u#?PLfwL*BR!n^np2qbCMF>YX7CEN~MVKQ%LXP)9{_eGduM#dOS%k6dYwiVt-fiIdLXph>>KS?xv`rujo1jBor<z2`$){5|p;;?~n5IXS%86NJC3P2egb|!REU{FhQ59@^^H>8Nu>7y7^OLFsxyTueTpLsI#&+pDhM7PM6v)FOD66mJ70W)c325ul24pB-466&<K+}TCr9Zv!zrLLbu(`dSAj13TEtSCi=HiDHNX!nO_?5n(42sj-M${;e-)MCMCXpT8P^cQjU|4#m>zNV??A@*rP2hy|93z@0bJs>^kyee-x_FBs3c@fk6xyb)oIVfXrhAdmT*;rFL<gE=oT<uv`JR#4+{E53<FY+?tLzf}Z6iPw0DIgi2gN02DHC95+Q1pyw<!^wxY}F!WT$|8mM'
    b'I)>BN-|qA0S;o6?qd_)BbYFzStOL%_aq~0DO*6tk9E<zYI?P#b(ObYNo6GDDW#YVP6J$MjIi<PMkl_JX$SbU64TR)6{@>3$g)JHjc=nUk6F@~Ea)B2<I}oc$|$5SWyt0<Oi`pn@|tNvsJ~|=ttS&$*vhi4_JyR+I{D3upAUdrS#My?n#}r8YgTv>H@z4;YetfTsVt$<x7)E>AO?6+<pxGWLQkQskk}Vf{hP86q)}Y1c4?$CFbLX2FgT$~L-gv=Ih((r)J}m5O$n(Ab=ZhX?6nhOgo(X-*?Z^_UdJe?h`>6j6o^h4pzb4dxlS=Uwrq555>b5Ny$O*MWZ^Y^l#lUc<l_Shj-DE|*vAZPtI3(2G!7<1;DXZmrLzkOk49)}C)m*^Co@?|RT0}Ta0m#(wh9@n$T)SsFN8*%y5X-eKeZ(nDfNd+q-B0?6aV8M0Ok|>*9cR<=DlbX0hl_P{f2}Wm=|HM_HTCUv~X1MPPK@THRPEEYmpRfulF*&)HiiU)|$$Sszuls9^)YiPVD3SY_iu=dHl#sg8%4x7tuWS6fEd)ymvD$!ri%WbNX8eWPd)2F87k~d{8ky6Lp|}Oqww9g_07T&iPgD8ybzAZkDFIEs6rMSgRi1VzTJ$SRTyvn<;CZmT~#8ROo)Lu>jQBqw+Ai_3p7wFJVHb49ruJ2=T0}rMpfuZb92Rhg+avW_`3OOgL(4>^tc?Pv$U6izd4W$%q3EDrit&-MTaT9@r?S1c;0Jxbb-|nta3V@)lN?WmZqh<?$*SrJm1bC7U5b`$%MIFkV?EiBfIBcg$aNUY@98{%vgwK7>6F#rB1?Z!jSaXqe;b=?tnivAw3A%VYC`t;`?=-69Yrb^zDGpWH<)x;2+!WT`i$bMOS?Th*UYHElJ=%qiBi%@Igq*gos1_X#F-TdW?6_pjLXK!l6&3shil5`%}XY#RsJ+)2t>5g%@cp#W*WU}P>3+S1u3Fl}Or#Bu$5OcTR&;86oPQP`T9^qpbhyBVRLcAn9TRejuIfD=~p0<eB9%MY;Uk`77q@j&#hr}~EU0_Uz`35kPhk`FUsF)ukk+vlXfeIWGn<(0<{IGgrTC1|yPel?3{*`5)<zk34GC)0&3mTTkBDR`y!No<jg0YBAG484$fCNG*IGv;;=w0Iz=2|^u7-dYH<ZbG*RtM0DVcjN;tw_qD~2L*{ItpsP$fDWWVVwUVuk7>J$^lES^=<Jtr3y@U@XbZag{e+p;Q8^#WDE`i;^9A+%kg*cH$2pA=ZZcv8i`s*Wi{m=55tU6JpT_zNmTlgH@&KO~?!31L_Z*~N*uq+0G~UwGok|z;gd(!2?Qzf~B`#?`$!XZWu;Q2?IU0^s2-AOWTFA?$;>Ss#l+*%A`J+hA7l3eGS5)+s(Oy>ZVh*MXF|BFwEPsD6zy4a-2`=!Q7pBz^vLC+@$yb4VgR(5R{a%3BmiYTTsctre$#MDl$F`0@Df#Z_Yr2QA8n;k)7@dG5+A!Y3EnmiW{}$dW&;titWx7Yk7IrV^;Ganu`vF2*T7YSg)sT(e?r15Wu*i(UElu2(3K9!q#rW<POS7ONv6;Be4{<&$_NAqqTtEV~quL>&s&9yY5BNW}xEf-D<=ib;(OUGonhdxh-${c`&HLaSEN1wD1UCU>Mlw}T%-JN%TtuU}eiqVed$;{<%TBpeUYW`$FCV+xS+8A#$ww-Yx@v09qF)gjoEk`NiV=;&2=d(|VJIj-7Ii18m1m4o^7(4i!S!(4Lm^RV`d%c{Ow6IITW+Z(K6UBo1Uogh1xA`rDIjMuZU?W2mI)?ks(A!(#<OqB?n8qjSw_M~3*j#`-%^tT%FT74iRdVme+~{!3|-rp19w_Zcfg+=^_t5kWN;UP)HS|5(AP)wQbh>K`rt|)6HqJ1V#F!FYJ}?xv$|!{k!iQOwPa4TlN4dw^DWakQKj-;fb3)xi|Rgls~WWMU}V9uhCG*&f9=AH@RlKNOu6qv&)i$~Qa@9H?Vvm;)&5WCEA@L(qyn4ZIZTxTcKf|Xs<}-ki}nJ;C|T0qrkAYlE`F*8E!%*AyJcRU<R&zjT##CZoD>)E%^(Y+QbvTIMi8&'
    b'gD^MWuLyDUM0DI+d2gF_(cNSTassH|S1RhQDV`~#5Go**)|6W9ekQANmwbExV?x6eY99}HXG-GdI>H?jQ7{r`lgpc^DWUUX%UT%w~AD;;H8~Gsf@1CiKq914gKf?1^SO~FZ{3QZstgByU#~609JDCoMC%f(;(9SOYr-keyy>E2YnoE<68T!o%mOO9NP569^gWFPE@GRl?AlkTTiIZa}ug^Y5ssQoiHuZzicslMmkND48P9b<nBTJ3JN#X_PT@gj*XG<%1By#~vn68Ezjx*TGej+lum9uPYpFd@|8m^(OeNLd0n|Dlis3$n;pI$MZ9m#}Kwqwq>a0+t%UKOynJT$1sl#B6&+y(CyqCsvPY+EOEKpzr3mY%7hyyv&!H=2txk8MQQL!m0te2lFs=!Am!_01x}-{vZv3+1N~Dqr|Eu?W@!`AUhPQA1R&u&Gl6Oh$tk4+5mwDFK2k9~UQ{@4R3HrlMAYj(`+Io?Mcms!ezg*N?qcAK!uSD`wUfK$ruO!zr!_<F<z;KKD7sc#3MK*Ib9xoOG#sRsQwbvSK5Pw<+tcQGP>iH2@H_-#$U3*@x$sU&5?PH%rG=7;wdOA=tw8k8x^y;a#M)`IGLPml`+XN~T|~>TwIf<3UPLQl7iR#A9W5ru^SZPuwpH1CC;*=uu`C=SX|}h^gRr=0($)oSN4;!z!^~JEnK^Z1<Z8ij&lU;Y*$$D*-zK5o6~I7Uk~I{YT$gE0uz7tBzn_CR;qi_jY|E8}KUq)zNSn!+`j4MvYY0zd_FZ>0xuxwBJBON4zWFUkYxWom(F+d|p&EA<VMr?&`?Ew=6+*Unb?<gxA!$S-?mxY+^UvN(L|7ho0fUFNo$iv#tPr!n(yVA%b>Ae8~)khsHofEZLc?!j0y`+BMl`vZrhX%=?|&9}L_4veMVC*yQM3#Uo#Wrs~c+E5o+~d(Y@FO^I+E1mpV9yduqX`{-gBk_a0d#ooGWxIl<Cj=5r*2A|!3z#{OsiMVDC^&&v_tjri9%`_MqlC-i*?VF8p`-ayRzvH-2NZ{{2E8G?GKHMCR24}o#lH=V=INRymIJ`$!)}e*R4Y$YC88L_-t(!>Zc9wGw?knwlCv7!=;nMpRiQ@^R!gx0_rd={_R$Fy2tWSPFSoIez5_iAKOLq5Qx{3h0MbQHpvYeB!T8h(B@k!(}hQoASSx@`2<e3Xfxstq(K+WgqsG%yN0q81M;^cqsgeK4ptjo?HfClnAtQ7nP8+}S!?+ES^o@5OgmkEv&6Rls)<g}B1x&UOV8(+~mQIYU&^!4(!sm=E7-UX!O?}lb#I!Yt4h9@i2NWkSyb1DCw`;>IXKRmi#Ym-54p1mLPW19wd4QUJTRZ-S;Km4}%iOwJBX_GV6e{Os@v?l;IfZ~VyQFH}<&1vDjIi`Zn$j{t>6?K34dyfLrat`9ht-6hmt{l&lib;7gfMqG&p7io|159`UG|^pd=jN8x6zJcTnTjP;3RHn(bYy33Dq*^V-Bw{hw+$iVg&{m6aosoB6WAU`Xj%{rvXkZLe?6SfPXSV}mahiAI9TEqNuid1#grG}Jn7$gbYsqhkm2{@CtQ)73?Y^^K`G#E^MRoI$ZqvVL=+_Ko+6)L%`_w?5h8^O9bG{u`^`^pHJM`{+FFS_U+YroDAZh|@!TJyx~&d8JgJPouhc&0_+!)daw1hL&%s!(5iy*UAr-d7VTrK-Mq0kS{3Suv?fBsHD)OIrJA{J=kmbz%Z-6MMBR&l1&7%$)t4<Ui$rx~E)a+eqRC+M9ZZEmPt&W%Pi`gvz!P)2SM}BWIGLO#2!b2*nWf)Nb?3_6$#R3on)FuDEeGmF&f^ph6NTA$<sFl~f7lE~@&GWsLH7#LoRu2ZD5LO`b?=x<Ijd%Btvn8T=cQt?`^(S|K>A4za<VWLzDAo__D77GAVhS;OVIR@U`Pi0+^;dPtR56u`Z|f%)c;EQZZ#4Q`DfYoHdnlcF>6PR#RfSg`@B|Ggla^0k=ZO;_{E?otjer@IH#}Ej9L**MK9nN5Wxl0>EjR-Utx=J0ttRuS7!`A0-g`mLhl$%wH}KeEn)UhAVp&DjR+0E2qatpbUr'
    b'Fpk!*LkoO6_m1W_XfSK$G{@MoIPq?IS)nTfGD{6DQurcL)%?M1-cSZ~RQ)KEJnj>MsKs5Me=n!fP28Bc|ve*alQFcBdmC-Znot=<WGW!QIS*(aW2Cx7!veBjD5<z#3n`iN<QkUk%FH#2UZlkb0+=OynoGJy(k%;w#l?w_mCHG|V=^7W4XEXjP2aJ`vM2_HRI6Nite~3YYa`(md$&$3*Nu<Ox3kK@2)_ndmq>*8sQ7+}+@xD({mR6BYjF+#`V1^Z{Lq04ZT<a={5u8)#lMtLuvIdOlpf+>bS6N;KRcHix-w^@gYjLlXPGf#{FJTXl=S8vCm<(8I^FIftI4$$!3+4!>=XEtt&yi%uit$T2@#TwFswl$`l>QLXl&u9jI_dSui^`7N5RuUwT#{OLPXYU20N(jhGD%OiF>;R8jid2P+?pVo|-su@UuL!|nGZ4g$Tni$c8ya)J{{p7vC{=9J`sx>4t!o|?ZJR~L(C`{nGe(aRX@En8VlKjbP#wk1o)C5vor0bxBrf`AlhDO)n4LiHPB&51EO5gva2F1AA7ealgd&uyt|E9aVxN5apn*pE0UPM^c$-Fh%u3cffb#;PDczbS>Ut3g+ipNXCCB9xXw0DBrA>d6rCyk|TvTHdQkB#08`q`_Q1Pa9KBHOxLJ&(67)ObWE9AP+i4JpUSifp}GWNlPxa2xDDsJ@uX*F0?f@Du4QW;N-3VlKYED>#Bmiv-fCT4H#>M@Jp|$6ZR^<mQL9Km6+hY8SM8)qy<pCOTrje^kESrNEfz9B)gO<FELjLlAa&%SP%qSLU|bSzQ=o+!<3*gcKfeIyB<3-$AH-GK&_Uc_%IN`Wkg+jw1g(^>OD>BRh5lX{{v3QHSlHLC&vFq{Wz-Oz!@v=*izn5cnx1FBVH2>Ub9E>=D__@UOx-@fjCM%sso*|G~vti;igaGb4p1vhnz10j1bdU*&P>)7179e_+v~k1EIaju`HVV$K!QAXyy{c(uQRJESt)yA=gEn^3wG{&>x~$MsXX1-@U5%|?ke>_t(S&r3zyN5mH@!`F)1{@YUN<+mp4C)y@=#hc3n7RI%QQDf^r4~lrFpaW$0YCypktwnU6LCd+QHa8SVP^6AB8EJk2Om&VPTOG&3G&{GP%^ycGoQko&SEuw2!@<czDXk_pm&<@OoK!R?=KE>oYOh~FA14pKytW+;+ix7HRoo(8jS@`;nv)6VmhAS-d;35wpJy2dz&nW;Bs1vjCgnp7RU%PMrKt-&9l&P+;Mlh=A*^Di8j)?cV0jg|#gbWpd{geW%9dJ5l3h++Vsm8!MC+rCRgCW*tQl=D8fC>hDGx=6C%k?1K{I&GtVT*YzE~rN4!^g7C*JZz`({UZ(&-y#%4+RVZ1G$)ymV{am8+$T6QoK0|BRB=kBxPfBjAFRaWx={$<((6c@n{LD$0qq@R}*Hom~2envBz}`YTQ8gS#2<@hh*tO94GZtJ6Q}EDaGx@Wq9UE%RQ8_onw=0UWggHKNey{yJpY3;9$A3^Wl0xYk=s8(J!5IgVYtz|!X+Mer=(uM{5D=&YAjo2nJM6`%&9a<4~E5d)*t+m=u_a_ZxJfpl!*ln3eOz@YO2K<&KPalwRt)CE`><saV=TW;T1&;^b3$TDAV<F>pQ=nYZ5=Mj-+Q2BY*;c!?v6(!5>#4Vq^O?^y_;-o*PdfBx=89f3L+e0*CcLmf0(O~DiE-d+&)bj9JqPGy#dx>iEfb#lK+M`pV2)IC3<To&Ah?0bd)3v*D{FX7sUZmZ(I5`?tCw%5e+cEMbSJxiQ0>c&-!63M+6^v!k@C_&DPG1FXSAPvkTDVoBa#YaIiEZInk}}_VYaru=_-*9NTF&S0b1HtjXRboG05(<CiC(+toAs_5SjZoi?%S+hSy9tT5AFRg$tD`#VZ)r6yhB$)H%gmQNdg-4Wnp+R?2BnDs-o9U0i`;4!6VMsQ`x4sd=3I{1=B5MXksPTPUxu+DS$jrUJox6ZX^5xM!ko&ThA5)6J=Y$6cogh%in7Q9YXIM?mfD<8SJ#zAIsQyYyvl=4TuN$J>Y=Po2w~J)3ZI!i!`$n-Vx2Zo@xg&e}$D;'
    b'Niy7!(V}q+=b_yHqm$tJAP!;7@Bw)@vDXC{ut<qhStGruvkNt6I;>RKXByEoK1?+ZrDOV&L3O!jLwUg>#+PhsP_Mm_CZfu<>7a5J&m$b3()prJiV<ibTu!wbec&zvEiKmSv1jPmM=SN^M6UjTu1?J?By~Jix(tKB9g*ayE1Sw`I6@%+J83%&H+Ja~&-68+6JO^{YRZ4x6)3pXPz*s|vmVE;DDVB9QD&pKLu>teu?ok61mP3u+g*VxkD-9z@*8<xcqE?LQ&~vs7BAo{E`B~s&rV_)B^@Qp1Xc<%EH%Ypvx#%6*5T#OpXbNh?wD&F>sbm|c6zQ+j7j_XI%~`v=AyzW7(L_M_V#nbi`mE~RCgZm*Ag93ip8_9KuY=bU`6Kl7NqMkWI$#aZeH&Zp#QZ`<swDk<0Hwm5lDy-OiYOcNQyMG35;~EiPMj&+24D3Wz*&N?0nYel-vJ;S@c7a3<y|aZY;2ik+jiw1xR-aQS7<dbBloN9q9d$2~9`ct*L59kr??_a{Fow7LN`ie-3D`t1W|-w`we2Vm!Bw8+DkE{a!i@&!eN1{9$@5u6lCR9=*-tXuY=Fk1~BU+tP}-UuB66$G9v3sEEnw$kYa5&r*Vhy6U1UTf5U@q8`K5x+tM$WAQmst+oy*k)2*x$5g^LTKm`Z0fAk{bPb-Z>+*qcwZy-sgAuAO4jAhVm3wZ9KwNS!>2=+6IhNNTJ{;FbcQ5FbT<AEpBye7pCrlt&xDdr`2EMSW!QPWkz)@{R?qc;ZD=YlP+9d72BPV$Mm!&I4FW0C+9NAIlQkgT}Yr~$!wTq)H3FWwdp97ywKwXTLW0Y(UhttFfuRaW>|1qh$2!LZhF`=zRSWT=?*hP3R%WA*`^e~wPg7Cb5TzmwVs|u<|^dq{w#f#YJj^`s3A$0AM<kDxIjodXlq#bE$zTrHyoG7U^5FPH(P$TJkS2HLbe&|1%qYjc-QJY)M*K<zU_dLsQf6>XTOcvIv0Q5R3_bxEqVR4DNmU1L*rr<B?)hl|9F&_9>#7Rkcr+yesJ${$3X`4L9r2%2G@`YzC!mx#{<UtKr88bjQdq6oC(foUPFI1P}3CJ_gXR!WDjt_|-G+Q+zEnuoY+QAyj7m$N376_J%_!l}c-~taKaY94QXU-qX{q%W$xZgHiOhiBve32vnb5a?*-!PrZO!mf6FqWu19=1}+lQfxpj+Yq{+Z&GZ*6Rz!Hv;IFDkg<D#x(U_Bn|rIGHL!vi*b0nbiO>w1T4nf>Zk0cjM*^*Em-bd(z%tsOW)hNiwsrr2da8d-JuIQ7mzUD(QDKvg)SNuBO-f#B`_rCSZUc3rc17#VP;*6hMCKl+OxL}l4-ZeoY;)fem}s&ve8m_k$vRuNq(cBsP4gsjSQ8}=-9EyRZUJJ<=heLZP#}Sd4|Y;oYcN~(%T4*uiRL&@6GSIW9L)&CGn5r*)oyKVQ{mY<phWok(>=)jIO|Fjinm;N;F~D%wL9zJN($R^_y58rMdL?XN<M}JvC(b^Hzc#MooOP*5b{5Hb-%>RRA9hUq-WeM`l>E7TuF#MNE!UgnSzc^S{6ocaqCw5%+^QtX51W9Nlspy~dl9yS8b_N^CVqmul*^3~|F(SUYfVrnyXhDwgUZl-vY}R=E=X&l@E1Ls+g4Sc8+l3_(={^(4-;Pkfl1vyJWB(9h`(Tx#mgz}K-!FXgLcIrYuKrjWz@(*3g#leGGuf%%6tR8D?~{mnjAVg%zs;Gjsha2k?mBaOU=TC?3$JHf9DnEqmsg5a>ZWO$7@D^!}GnZaI3<`xwRUa^QN8IVl~cbVfd+F5E;_CVM#5dL5PlZYaEPNG1Xj1Z%O0`w4JO*@SkQy$RO!_QnI8D|&BXU?BP<rZ^|1<9s~c%wraYp!0PE2rr8bEaG~V9T)@L9Y8YW+`uTw}96D9ZQ!hNr=7Bz&7QO2}SW*>Tuy4sq|8uys|?&bHv*D6>m_{x5TxR@r3W^n?|hgWSHD403g9y1f*UABHHuv+23cKr~lO_21b|=>~;b?iYrXr9_V8TQBdxcZGgZpAn-Sov|rQj>wy2eCKMbJUz(A0DF=>Om1^tp4!4iLF>r'
    b'<j&{f3LoX0sH4moeoxE8E?@>FWB!=GO<ZV$?spe-Mlk;JD|koiPlMcBiC>Ak{SpT)-r`(MVwO~C;POQt)>p7&WvR%f4Oibk<BA5>+*LkVI_X}BpC-)TMO?`p$y-c2%r&6i-SS=cT&n$mo%{s@W}60CaFEBi@~I@Swl4n3S!rF)6>o~YXy587avhrk@s>RlY$^@T2VsFo#I5R$eGX>%^B%c03SJh)dcb2lP<M*eC@XBBEE8^;b^cX%B_&K60Jun5_vrHiHofAUD`ixOVPhAo?uX}_tX`{gGlIpf!Gw_jm(ruHLSY3qtUOXhaFD$WcJ*;;JlD0+z1r27y-&r6y7)o0aI+2igbd)+4cxW+)RTdUe}(*=MLiJt_3BL~7-oH_s}1ATR-<Q|MsAZ=$wpthTLIg1TZV1O}v%iSEmkindJW}WQu@%ND-(;(=ZInny;eu~dFxjKsLUTaZ5hU|a_`&JIUcm=C6A<-Gk8@V`r9;RglIpk^H3ydu05>Ex<hL-J7CF*%c@mvk|r5O|s0px$4xKk8Xt8oqs@GD+o+LW-hXU3(D;!-xeFlb$fBHI>yj%G&;mlG-%_Z{8OM3e1F_xIi*@B()``TZSO^bWwj!jc)A$86N%@wi0xmuM@&6a>~laR#FC-yLX<OwH!dAQ%yyi?SL-YgCloJz$$_=8DYIno>XhBjGd<*c$$YQB#!re|h#)!G^a&3|UXo(<V0ASs0`(8yrwNmb6D=(4FP4ZB6p3k4<$WktUX=HR9NPooqKq`}~Osgo~|i&w0r%E|5R`@8+43OUo;z7^QdqN(>yp?*vLD7{0!nXaV^XHGGEX;G-FvGwA`^qWAsI2}jrG%pDcqK`wS&+D+xcoDJpp^2GW*QthOy1me4E5`efD%BmWq8XCXsE4{9c*vUI)My1FW>};x&CU;1&3rs13BV@vDi2S*|-?)Evdhv;R>`?E&NcBoxIpR+Eq&@hRZM&}<MsyJ35jP6-f1QYna-yvX*{2xu$3|!2JGAyJJ@x3(>>}Cdjn*PWm!fBo`7E}2Y+|Sq9wh4g!(^KDg#wk3E38WL6+IXP)SbOOm$|1X&^~#g);h5Qo%3&{rOZ%F3$PGqsk{8#4{^Q0qN)T*`Mi7|Q{BB5D|cRg_<FGrl5r*Bj)iwbMVr;1NfdsQ+O61TH@7zOb!KmdFJC%v=L)-o3l79m>zpOctvV*ZR997CCet*hSoLDEm--n4(Q3M~f|f=x6MM+-7Cl-_ch_Oqu)F(E9p5hiXX<kn%EjBL!j@JgrIxmFH*fL)#%}2B+qCjR6z%|%;j}(_rUiAys@uze?m9hyKtx6OFmk?6kX}^AU^pzn&|*mqno<}sfx9y?tD;K+>T95rx1tRB%*;I!WrgSAzM1_2-s3Y|X{U&^59M76nY6RQXOkLioOROevhUG>8|f8Nra<jns;$w+gTX4o=}Q>PwB@B#y|{los?Zr|t~W++l5x>`&!p4j@R0py!xoKj%w1k#xxTWF&mYc0S3Us%saIbrn9&}DIyzDPD+oft$l*P@Xm>J_{g35pYt$I*3=6$Med$3FUmji^;)IyTt4c8%d(n5XEzv=jzC~lyQCw~4!oaRi{m%xX)S28S(50yr@_W*jm4gC%r+l*EK!$#Z=jK)hajj9qEb=yJt%d}6zef?V!euzOyujc*NPg54A0WC7b_a%m_of}DQV=x$F@e=<<a3fB1Wtx;!;>8%vsF!L*wfQDb*twT|6?Zt_cf(t9OA+pXIDg751;Hj@Ua}Y1p}4Tb-q?#K}?&lzY-8MKh$b|3MSwQxJu)-ZG;XDR#22@#Q(<dJzy-K6n~mfQW~JcX+9L;OToS4ibAivolDO3dGm2$c(uAVTIHpl|8DyxkIg+W&1C{SxV$fWD55MUrEJ3Mz+BnDq|r}2+7<u~VPvzxs8DNa&PGTU2$Q_mNjx5zHon#>peTiNP5JEa^NS#EsCqc^Wt03w=+Q<;D?9D)XBS8Q8`^}_@Xre$sV6?3Z5}E?pVs@lbz>m8FP5mKvz?*!3FR+ui4f8mW0CXl+@lGRO^otwf1ct2v<}tfPNd@5TZ2IWJVFf6)Td<zO``S)2'
    b'NueJaV=<jTA^Xz|C<oF1%l7AO3Df#h1CJ2PasL|F*N1g7%2GDB(=MF%AhZ7Q$YZT6UD938Y)-t^oI1egtD?soO}+8Yq_R)_$#unZ8FXOhdY_vm0UkMM!b>VzQ<y&Q1nSRTj4CIUlh7|!v3IBa9?)o3112=!_uZD-@5gha6xE5c}5rOLMA!sjt<Y_v-ixvY(H{Vp3qZkRDJbxk6vezPEz<xFZKN?dRICG-FONtfJNdA-%-gfxXX;$;2Oh`WlN<lMUCm3UvuFM9L4Afn3J)<d;GQ>2fyqDiCr#U>K&?3z7s;nA8x}b-~pg`y=nlT*I?z6aC(3ibA>>uq%6)MXEpBFv$!4%&FR2-MH!<{xI1J4(hC#O6#wg>X}=)AQ7(y0=DZeP`Rx4*|LR-v#%+z5D+)L2iP%BfA~hY?a%6pVLd6c1v!?4Vv}&^i?>`I&{ebe#PcKH#{HA37pY+L*2xkL$o>2uTju<%xZhQOZTk=tr7igq%1FIeD@(CKaQe&&V_SWTmS-*~kF9!MC;ShLp=JqQNpvcV#(K1n8b$$y*zrO0WQ(IkRZgk9^Q3rG##{Ax&Aq&JT3^(QCQ_1tD0@<2MxFX`k(emdj&&*LAKB?cLdUERLokhVrK!FPKc2DcAsUGdRbdrZA(&^bH<eCkg-DWn_iGfwZIJoM_4&JlBPhj`$^Wed?8LH{&T^(sL`<JW*FuXAIz<K)guh}_*y>kzDf3JcQo}7DoUxO6GanmkBd+isToHZGE2@Hv7#Xot=_;vp5o`7%i{;8*Om~n508tpfY;oz-%5iBw-)PID3TAyl&QR;Pjw0$O$FnI{msdVcCUX9;vIG@m8UgHW!jSM8l|2K#D;kSe~b)E1tv6r#SfVZdmB~ZkYOpjQGQX-4ef{^zS)ikh4@tlT7@NO%jieTp5B9c}E1f~9S%9{~m{(BKHb>6$1ymV=al^gzkbEb)zEj?nr8Sx(sbnCtBRX+a<T~^STQCnYf>q>|cz~QOCX44gj9=ELB_|E&AFMG^$)1CeqRTNc}y4UIQ{|`i=@EAJ=CDfmW)(eY{Nc@Se#}2AL(^FkPV5}U+>5`L;1f<uDxGKtl2CLR_TGQ~JmP*!Z9fhMNoU)Rk5X@u~VCA^ERpV>@YW<Q5D=LVxy#M;Bqp#384Ui@AU?1dMa!;cT_cLQ<2n^*xHA^rXTr@^f@elFkhFQcGV354XBKW5e#Y~B2VaqB$cL)q=?3>pBFOtO*kH<A=kty@2go8TQa0aj!KR@~*sOuwFPR((~B9i_g?CIBEIcG4jW)&I9_dx-7DPv9VKR~hfcAOdhXHZ0XT6_b+d`di(RyyKyHz?VhY2bt6_QZ8NYwRtq^EnQo0}5DEGTfo?c*idD8h_KtM=w$zWA3%7@HD()1S0q=ozahpQ8_65xBK<?x6nzF;8eL&-1mcyJNuq*mm={=Gsl{*b!`w?{(MXW8Nn=`wlZR`BHH8W;Bs-E3OQ%(7FepV^XBRfm0R~99g>K>>S;)2kCRA4{7JI}$E_H!5I;XrqA7^-;A9+tXQUURt|01VQSFn-pl!;FL5;~b8)x2VPqt}NX-RllH`p#`G}yudvbUu^zaYEC2uq>y#QuKHL~2<C;%^Zp0ih*qc<MLl(zIBLWXHP#48L&X$2|6QddUAgyRH$gQ@C4G|HXCaCfLc8E*CJ8w7q*``y=FTxsDiQ3S~+A*hECy=gm8cwTW)=t*1)aKZ*xCrfqDKFR173bP+{@K?)cT313s{qlaDwrX86BvvGHr0gXz&GQxvMXM9HWAxpYpRjThRkOhO@qRi>OMsvfNkBlTsFk)|^vR6X!nQPY>gf<lPd;n>6*OML@A9nS${KP4@uppBaF40xj5bQvWXy=JQQ@C+v0o$JJyB_0hE4sV&|852yknY?T_|W~ge)8|YIIO!(NMd9~Z?vLQo9V{<haFR~T3<CvfGW}WWZt1#b_r355lO<e5_yws{9D6A?56?@zR@kOpw<Ifg`U&n7fiL`p}{K{A!!k{vveP^;r8B82$92n%*Nx<dfv6_0>Udb7#N*E!a=nK#0@&V{{<=YDkY|fG|%rN&q{J>q2KqSi!44'
    b'lx=3}@h1`II3Mz7A1^#Mq&IX5<U~nam;opvTH%(gHclm1@nOOG8&jgzKe1I14^Cg8J9M~i7=1`p&VwCB>#pU8`Ei98(z8IX)i;{@5>j8l3gV`8i0`ZhrY7mgk3bLc01y)>kX4uSiz7IJEBM5LZvwAc@o~!KB^vK$h&oPxp!X_Jej)g!ZP-T^i>S-b_yf6xXbW>n><V$-}dU=951}7fnhA9bOg_ik@2wUnE+-W*+!Bury4j^EL*i1Oa6j084rM(}DdjmQy%Qps~F8BOOz<0qKgJlN^o0n4sVHUZeO?>=d4@UFyNe3(qGc&Q}TjL0A)A!R#Z<FF&WBG9HdcvxvNXD#-$b9&wLdu4r<bxluNCF2G>_<rtWN9Roaii*Eb?2Bxt$vpUZ$Kj_fIij5V(9zKg$Gm1hemhnc*7Q=j3|pTvKps<1g;}Ege7_o2Q(EQele9c)u((Ael6&Kz)uKlSPJ-4e_R0hxh22g^E8dff$|EI^V!MJP6i8fg!#ZhedZV-G|14eyf9}+%PWQ%PBbIvJ4vlMj*cB#w%Q#@bfo%rKp5Yk(*>_J$FnZHcBIM&K_~z&Ga`~dJ_mY7j5yI6{WI!^EamlSNaJ@`P@q5qj+JnvWiSSJ;slF$t1*}rTOc@;kjDu98^CfX_yFd2*ZuEM<DTEH+s@DPs$}GEY(P|jok$?J#f*^gn)`Hz_(ghD4_B)>l*`$UmG$j~b$cbg#JSB2NX{qFC_XIimy1^ez#EkPkO_NBy~;M)+E}lP=uIjtGu3@@d|3~K!tXrzoudyyB#1lO=#SZ8Qp<`dy&!UeRx`2IP9EvWlp>K`LV)KSwmEtvG8!`KZ$|}BTT7)izFC>9#s8HnWj$Pr5CQ3ao}AjIUi5t7`3I47+DguTMMh4@1k)9nqosTwt~ogTdN2H`^K78`A74U1Z4UOIz?M`FL2@jRTuu?qWV4NG?6UHdG`SCAFhzhc*K_e?h5PipXYKpywh@PW{0w!W>D>Wb*~R^u`~#&mj^ZTty-8JZmL*9ssHr}x;mG}?Ye0&Naj2O_6Tw1}W$$b~Waa*T1cAx*CSR~o6i>pycUO<0D-Sa1k0g4~j$?z5)$UDJOjPA9HJ!NB56vvNiCiT9thpHu4EeMYQm9pjz{emDhol9m9Ly;y(+Ran_l`@e&8hXHyzlf=gVzD#e31;bJNuM|FCe_`N!AXSlh0TD8tqG7f;QPHO7|8T<=qawB7fG5&^&0)5?YlUifGbO@R8q3Q1+tGZ){?OF>ernW583yi}L{vn?(mJ)qR(tKzWqfDBu7wMS=Z?Mv2Zj^%`?$?gjqE*ngy0syCg!RHV1%tSaK%<}MxKK|GE0gQRp0E8&&4RMX_ku=#QfG%m_t9C4*y8zokfEl#Z^^~%H7cdQAMar61S8_6AX;Nx|wihq;w;K&IwvMaq;@9=VuJ_@DwL-}bflx8O@+Vo@s>CALU2~hGrOkDP~Fqq6!$M<HL(_iNvPC6g2#`>+7m<7Z!#@ZP#6-v2>g_N-<O@T6;KhA7Dp`UT@>>)dYjx<%S6<MDSs)R)w5fD8O4@w_kmmjmQ<%1ZP`et(51IKMz?tGi)XUTWYu1R?Dw_sn}ONPpn{Bb5vSzKSe#+L1PTt}KDAIYMT8~I(3(snT^og!w6mquf4sPdbb#Pdl?NR%H^c?bUY{Zf1)+LTH@=Ul?!XtgNs{W3Ej<39NH{nZk;5wOd-4H=nKbTc~L$_(0g*`q*nKT4-~jSR-MWORJ-;7i^H`IWK4b}`q4;CE<->x53_UJ!jTjdGMJdIJrc3KNt5&=#T-6DJV;)W5lGLqGJUSN{&Pzr&eYVY>1aTvP(LeC0g5pP%rqIUrcFB0K#^+AKV$y}%B|za-|3@XtvR9Nm6Lb55;1#-RiYv@q;l^nSWRUvEgP`#xeCc4~>l0xj#}nym?zxdo2EA9jL9SS`u6*S3nh<FSo-%~5Fh9Dny2_Ab1@ap1hP^~yR(2a4#WmF(B%fBTsf6%5uc4k+qai@Q*XHx<oL^?kc1%r4dn5$!B!Wc%f((wf6#9OM{77Fhuoa^es(lBPXqM4R8}@QZ1YLh-i7)5|Os5FngLZ4'
    b'e%CQUikwUNBKP{stPK^lrX_cj=c845puK-%abHII2L$M9SJ_-fL33p|5JRxs_(IC%T0KokM1D(IBR;zssqxb@<m9!mx@pRpT4y<d%KD*i8NqPT}4(SC_x)4Y7<<w;*^snUlWTf!!+aIXylqs(6;xu!U@PbfLIE%NM&S@GEjj8j7=IKkWs4dB(vIh-5qAj$LnAwvsCph=kzUPD@61MM5}ZIM{b82kiwS28zr6J!INej5I_KpNP?3p1?J$>c<jvk&)XlJK%S6aHlBakQ>x!%Qo_w7e$2<0b6;fqV_9P!mTU%<6lf5x}3*OhxrpX#|)X1@k_#7@P;_@a3DL$k=cpvu3G;gk(I|2p7YNh$mwhDHy~#{4wWt&o7YQ48KD?x-+bZyT27WbN8C!T(DS7%(h;`ab-9GPu4S3qRC(vg(Ovjd+9;lKnf9J=KW`GW<X=)Ivr0rc7Mv=Ld72=*JKE{D39r)<lQo-kM^DXblxCCQxwKPBDcsnjT1n9Xt-Y808nA%xB25%FKzT!{9W2R7+{;}mY!ZZ*jO~}mnR4?nYKVFMLTt|S7gvP#g9rC6=PF=@@T!LulxXG7IqJmGO?oqxVJGEbak^J4kCP0PB4#uSBgg{6kAO<!ROr*X45s&E(ObG&PvQ{9mtCUJh57I2ET-v#P)(;qP!B?|L2Jl)ie3EFx}Z2)#c0^C;?=U1k^~;M<sx~(M+46^v~!<gAPhY+eC(n+3I739nnD0WHV}8)sg<m-p@hvzI6a`-FA-IW;oXN8Sw3I8jto)0>YY&lnfneq3Oh^?PZI4?2HZPBbMr*l=u@1epg=m;LK8%qVox6{@e|=KIr4JR4uka{@$K<uoIDJ1Wy@MFxX~lK^ycQOtz0qFDavQm`||>wiBbQ3ozYn$BA#EPf-)NAU8PV#7LCcu*srQOfWN}A+>!5Y^_d01LbV>3iz(n#KkJS#;j%9@#7EQ_bz&~E>9X$BXW6oYQA>psHG8<+SfFG|83gDyi-$iioV0-(mW{u<DKWOJCuOAL`Ii&&bkx7ORW5Ak>r-D-!Iqm|n&`5YL4K9~s7UC;lFad!qYc~SF8(`3H!_)!D?GVS6JYCSru!_BbektMMb_qWeUs_!+~NhZ0mEOZYqd&Op&jvA(R>d@Qk(~6?+s2C5a{_4ZB+ApLpzf;*8gwi434xL3P*G~#)bK(MUb7DrWxRMfMxL**=fBF^B8#)oWtM=_`ix-6eU@2nRj3(VjR0q=6jS<M1@>pcbb=5l1lS_<^AQ`hs}mX%_{-is@8>W+M~@5vnJH)#zDTP;wI_lyDcC>4JwtjkmgxmOI?jkt7HZ^_-MikXhjhdYM$#(-wkDTdOocBegP&$>rtmBQUcEGd|~;DY|y#qn4b?aT*xfgx;_agJ3A=U;lLGTH_@H8pez7zTzOD5`A!Jx4);osR};xUbvwpB7}KXvqsf&H{(Hc7<D@dnmsi{EMhT9(8mbVLt^RWXd5XtDg>{GBJ|ysj>|&A=EAs6FW!nEjVDjY}13m8bmsnt%oDoqORfp{Jai$Vzz?Yo^>`I`XX=^}n0sL%%JzO%&+MpO?hkjJ9@>l{dOafN~aWmIR?CF^CJ-h-deK{X4e%zijz<Wp>2C@blsCCdT?M*ce#p_|f6_0x;wpooWbJ#&l5&FEW=Ovxj!ag{E&;EFLr@R+!;}nJ9bd~L<&{iRSc?Qc<mIFIzE|r%_arAj6xD^@wtgI(x-Hb6UCBq{@PX^2J*)Y!#dz#04nK`;fVxwiTCDS6)TZFU}J$Aq^jXyX=<Euisek1hxt{hWwB`ImQm5h<S!uhRY-!j}a5J05tBV3h2SXxBojx^FhpvL>p<P;ASi@d?iWLdM^=ZL$sa(E8?{$g4-c`wd_)o0*O6jZA)uD=_6a|S!Hfculf`5esE3Vv-d&_!>NQz+UmK(0Qcc`y2a=3q!jIW}h8*Fkq+kDZIbm(bevlnPG_;%${BKUbHk6TCFK>rJ6kGk@&vh`H{qTOt1IpRM+RQTT`oJ&M0gFcj(z0p@3{xEkHWtAk`HIhbuBgN`ZPXT2fg1+G@MMAZ7QJxMKCG8nPvSu8to_^YKye>F|Q'
    b'#GHjD@T_}V6OJ&GC`BQKpx_$9=?B(>xa7eMOLr}sGf^1%wTx;1MiHNXfXUD3m`SsT|3^ddlpr9Tq|(XfleAb*gKq$lURbD}Q$59>_$wjUiC70p6`nK0YdO2zicI#CQrG~NnPOJ!usLc2gRzgc<r#}$7`xNl9AimnWAu)?b9;8Z9`3ZK(=6!?EdwEgC>kDGpo}?C3wl-6`jyP7pn$AeJ&eqfakuXU7C`AFGj|MIjsADdsAWjW;ornMBHPr-gV$l<0~{PzQ@?Bbm<-1T?5MxXuC^pirKyPIwoX=)-%!nadek^!6dW8xbbCrKUGcxFPxvT=)#k)mKYboogTgTk6ls-nr*~MM8g?zG@3D752&zk<OP<H{9&NbzTc;2riPszn7R7Dijt7LoRGq&N*?|33JFQ9co-)+N{++FRc#%!5*siX6OfB`iyT$7GQfn+s(%%<icn3UPBzXT2z%Y_b@lYMw+?G^$8G#%q@3&k1{^X6aBbKOoct`F)T}7&3vEW6~iZprnn*VD%5FTe|7EG}~IGv8&{IYop2`!>!*WjfY7RyrUjKih~ae^L{o)=YufLsfS73AeEBwNu9{D$U_H*=rk2`61xh%tmoV*fBqbwu0X{MugL{DXD*-6jTFCB$ckr8+|^+rERM+(>7SW67G|!DR4`4$;z<kMIG8hZjbW$M1sVqUt56zRAWo+xx<Ki?oXJ!9AtPo5@bje%~{A!~c%X0qpMU?@ee!8w7%$@8e8JrzNDY)jKS>;n}%jl{WfcuZv0^f}SHf9I)`lJpRX3C1?Eq<lZ!U4!~eWg+~`5ODk_BSW`+#z{K3r>>`G#5~11Ttqv@0$T+Hfdp$vs)}Y3LvPG`nFDCfsK0*zTWuY?7U@`_5#{y;e2gC~2AUn@$ZokppHaL0e1*U23E|hm$lxz^{&O!eDfx8Q;nsBIz=bdX5czwIff=e2ocANhvt5B!w7))w>(<P~0^1*HHvltmmMvP>)93{?k!o`w4Q+S4Wc(0K!a0Lzd5m>Dg4I%cw{}`Tk0|@&BPNk(!^`GNxiq6h%IrE)FC|aJ={?UXJSrS)s2Qr97F`hhC?ID8>9`^aEZa)ul`8W4OTi2<AHe9wVRbgjmOZucJ?Rw)73+sm%w3uo+fYDwh!`{|&u?34OJQRSslcF}YAEq3&gzwjM_z>v-hV%h7Xup=At05fN?2L|xPxzBWb<~_IaXg<tN{ZXjzXVxOjU9N%SV`IK@O{qbyqeV-(di;JKG!_=h80+)pw4jqGxvpcV4kpE^GuVdyxo8!_eRnbt7;59E5|j<(ZjCD);ti(4zT1_ulOBy=hhx%TdBeK3C{<KV>({yk&)XvH;0U`-GSa@D>g|;%AfT!6+v`L;cFW@$!ESc_!)Wc$gLFT72-6aoC_xhE~D9qk0z=oQjzJt$j)G~UL||Qp~U+gkM!L@vCg_nq&#&#-^R?;oU1%ANI=ZukCjc8CMPuVWnJI5T%tYQw8`s{+Lc`#fp_><MWOmKi9)`3G5ryc2uUU)g{A+oEq`Ii!-T(cBhH!s;33HRG&tFatMS^AM3QXA<;p{LLrK6ss@QkWj<PMX#AOT-(DK@<`|F5Wb^`{M!7C{*a>@|;cdNwe9#X-I*GstA&vR^7Sgw=cH<TQkQJ2&gu(4+9&qNngIB3(U&6ayKK}z%DV5Xw8+yzhdWR!U%vn!xe2GBz+OPA|=KgYI6hB_;xw{I<i!T;WrJE)62Z#<_}!Qchl-&90viZnafUe13d9kxduvDLZXO9{5jObo}v^HOCO59LNUf)y0oB%HoJF1C1PSQ8>Z$|lE9A@)=zL6Mvcki-G&2GmVoG3q&vtswqU>e<V8=)0Nf8dV}bCXjKESthE`n{HET>*$yDuJG9UI@qxwSI&Z`XY${?W5Wg$nOW8c7W38p%hhSZ_(8Y~xM{i?yZyI)v$d3`E*~FZlM22W9Xs+@HmD6ed37Jb>sa8NX<m`(;5|!r;dyeh@EW|#AMOxV!fy79-|4q#RdS@TC{{>$&`tqRp_pS3ZIv%>&b;*0PgL_&87JzJ99da3V~4jweHvX2m-KQ4WdsK#&&_+yjz#v$)kHeP7iv'
    b'ao59nJ+O41bdFmdggh?N;W-Y~9-r2WZ=!e+<V^=b8S^Ed)<WizFrsWuw5%ks8Y-xGnp0mm#LTnz{K;|8Bh+?EPo-`a5><}#EQe)4yxBdn1{y_9((oA`40A3pL4rGAH-S~>OC^aT9qk^^s#Pw0(Xo5d@|APuz%)(Qov!&c5Zj@NEz!uAI=xfyxIDE21N_6pY~SpYGX7x_dOCO+mt^4VJ(t8~@8sp7RJJ6W}#-_Y@9iPGbd(B2EQ=_{}Acnb`4%{YycFH`!fXle5y^whMWh%bZB?HPV1^Y`I&e7N&G`rfm7O1sN9?T=;E{Y-Yij9JZ{vEaETJY)qV#Z!(@;-C?NH%OB^qwf}Ipu_Zpx&tfEa2!}5n+VmfEh=RnH6VmC_0W~KKg%sSxzPX#ZXkRy$t%snKHV7Z4Glo;mlh6SdTRXQ+)JhrG|1uD6lIwl?Ub){_rgf7GYAYOCWb?4x5SxlW%<UiLnvsxhd*I+K6U~XvFfS$)K*RqvK<s84PDqg{?w6MOgT*KSp5_9D!t)z!wMeFS&IE9LR7ti07sko9HK`@>pGam1rU;u5vo42?Z;*W58{Ldh9&G>RWSC|^Ki{+=E^9)`GOtXyHo&%iA47&D1!UfJESit+)Q>Hfo^>CG&<d&4`Q4JOwaB7sfKGp(;((Hkw>hO;a5zGE>DIz)RB6!4A_b}T_}h#2tt;RjUFC>8PFBL!8R04$@Sh@rLambchovx8#*N(oL!+zT2U4XTL>8CSqKEpE*}D>aDc=7GO>y6y~26OHP>7=$DK>m?!ID(+;W+VCUu;XDDFNXFJLs3+j*X4(Hg~m+p{2rM7$#-*T*6KYF_sB@NF;(fI0D0ES8p49}msN{B)z;<AwFZ3X^E;IeR$K4+5UcvUyE%I`M6EM;=uoPk>_DC4MbrD`DH1hvBi>T9Stex{vRL#L6da;Am@94HSIv-o5#ErtZe)t9O>2YPt?li=b0?bg?u@vm?U9_D2@r&>W_{Fc5V%XKK_iG|(ZwEZg;w=q$=Kd(;HyctsV$$u*<;{Y(`%>yQ|<WqsDxyB{=ym2cD4g~S*|#dWg_`p7y6w`F{}X;uW$H6Z>6?}2034)?NK^gkuLDcp}bRtBB4rod7PKQF|A9?zB&C8H`11iC;HTt_g|=@S(cilZRq39(+tv}u>Cy9%<|=_@!b2b2?eJF#yx1@*zCcHDMVxkx*s*)llgfDda<XlYqVEgj@@&qC4fOL_YfL#G^D>^2BJmDqy6dHP|iZ@y-JlPHwgGZY>_-YPk}GVE=sQ2A|%2#_$}x~hOWXgUqY-)%ARAL4n*5TXBkr#2bK&wM7PFCQMfY#k#K_4uZrOFYTe5B^LR!$mYM+$$lGJ>YGQGsD5U+$+g8<*7NP?dcwRaF$YYh75BG!KB|O@k+Dy8LrNks(yKW{g>;~79iX@)3UJs5Ehih6A*QTe<fOw;rjJO5Gf_-Q1@p5Ft-NT2fG|6wW2wHzYb<j8TXP?cxYociMUu$6_vs=!sK!0Z1P8VV#~4HpPboK#0al5LCnw`1W+w$VJ8+b>I6njHoBE1=9i6UvHGge=Q!P~U@gy4vrhKfmaUqW+z!ZaWhgw||45{CLyKc8DAqLrM4Xl{rLy+X?20PO$5!uF|5`<?SdVk*wD~E$W5ZTpk0~7@3n2PQeFT-Z{t8f_egsSZXGGT3g}*g|JeS5|=g?1dw3*1rXx-iAH-Hxv*@@4FNG_p@xY$kLZ;kTp7tBeU&3jf0dTrd^wYi=&E-nm}>^GwYDmt!={1^m@trq5xt`;{KWobvTmyIQ`$m2klaq+!^DfJS?LkOXTeb*WAw_AU?V!aygXji8t|EBU$rE*W-nis_dmbm>wh7>1AP`PYtwnP<U5!XN$UVl3Z_<o3}@i6#i+nHMK7N8}FuP+Z0@3^px5_+(uDo9C!6Ju7LVQzECei<rI*_CfCG8=U(*A9BuDUtWpu$u(NwWHIO=Q;w8wEwWe)jc0`@GE=_fTP>PMcU~6-RKE|X)u;)UX^*2ysbOw%oa!53;tBc{b*CMye*3Fi|z~_B*J!ZCW!3Mgo~8=z<=f~7TU*5!u^;Fb4xHpq7_y?%'
    b'K%EG5i<lULW(Cn!dB1k+K^{p^-EuKBAB1FS{8DVwEC~G?J7{PpnJoRRAYXD+ZU+uKZ#6RXF48N%yN;?y)b$tL!SgQ85kCOHotdL<`wghc3>=t*&AhISs{VT@It24Fc=-Xr6}$Y=cD~Jv4Awyq}mrEw8Kskb4pm)PcwC&!b_<X-Ejg(dBy#u72a)2$@XBPgsW#g359~>djp}T2t_@e12jzT<{QQSlrB5?Cl3FhnzI8_QN|MzC6EYAGq^^Fm2jn+dh-{y+6+I|d*R<?&U-EGz=qI+8CG-4mO5-Gewl5%=q=YC6v(VOF5_>{mr6paU}Eh!n`HagjJ1+qhw9=QApaMT*>Vy131r6VtZS*7|7OD=OV?j;59MZdW08ShaS`EPC7i|kxh4q#_O`X$gWtS2AV3Ympi$exvDc;cb;Bvl$ahAti)$A$?^%m4I{bZWL8^b~dwt|xGSL#jCgnjGG{%FenzRSbJmbQD_&;twGS!+rzQD3{EB=|Z6l)?rAuv^L$g^f?P``6;MxBiQx}c4x5tykMw>WpqLGX}hlLE)teqs$wrZ6hdo3@&n0`oeWVLBgW`nAeTkCf=Ez#ihQ{H(KFoY75@g{f>84C71uanq-U;F_h}Idg)4L7#6zsP@i<(0xivr?F)RGI7Qf%THCke;yfFOl!qb+i8n_ujTNsn#H2~QVMN?*B8<g$>mylpx(v04=)7MEaW!H^l|DwWi*RW%TF`iEOdk7e4k97RQ2~Vv}7L0?s+?tJ>Y`0x|bRIfy^5Q$cw1;Gy<7Y`^tz}ShvlQ+Lj@^d7>^hZ>WizHoCb-wjJguH)`CUgT0aGHJC>1HjiB~9=XIG<<2+{CQ}}Uim38nQ<(x4oV1M_WTq3j&0^y(WbMI{Yh|aOB*8$NQ^!L;t=8(|kb>v}9-q=mExNz_d?M{mym#Eb^C((~`FD-0vROW|@dv-e0K)lhRRsAx5rM;B&)K5RbBJOV7R4JFS+#~D)Y3yzaCd-x5VgDR$(c;<ix|9pH6XjH9`XSeV&r~4eDYjPkmxOOWYbvpg7B6Uw=*GFk5+HJeZRcMUjE_7u;_KJ;EB(00D}Qj@BRSiLb|=v4ER#BKDr1rE<r95f0OfD=N-58EQH4*qjX@a2zZsPoW!!y0u?@o+r%y&H8yKPYJbKZpE_$9B8!Exx)C8P-*Kbqu-U&<Z$sF=G9-%%XCuLG0$J||bN^E`K#{~WqM?<jHTG1v_TSaJuCc>dbvE7YqlxP<Bbyz0CT<3ZwexxnAwFF}voj_gC`N-bcS}Z@8)1eAfSBNOl;PY98a0RL7SJH~=>ZEcd~*u<dYr?S`7k{6Y0LKEYQ(T<^kV?qDy|kB;@+7(otdQo6dep7PUOmLuX(=V*By_0L#@s#=da9G!Qh6*7(!V>_iaAt*o1>AN@?*KQi@6+<|z7(PSwHB4HA2|X+JG6MhN*Ymb+iu2qbx2xr8Kl^H5RXb7=#bLQyb|qQeCuGU7z!qJy3+0sqgSppfWzDaSGk6`utqUag|E9i4gXjLGhto!*_@S~)V-afQLL5h+#4_fuCbtB*W4DSU>tF|<vwm1{*4w?7XY`6cdH$QE*5KQHVA7jK>-8!i2HhgLSg<?mMdt9y<_+4FT<=0R+`>#g08l%piLTTfbrdo&W#2Y@#IzcWRcK}<+aYUye-v$IS3ZY=g$>b{Q1nhI5pl$yP5lRFFQ=DcH&{CMz&coVl5fOS}7{)L_n3f@O~e{WbJA~4U~cJ@BB6)Cu0TZIhXeXANoBeNd^Ob;!x@U!T%q;pC7lka0i7yZdrOjniPna?FjUB4D`r$h?UjzDH}R!u&H1C7o3DoQh9rg8$NWRc;*{3mt|E7VHNpb9)2D`P?HMY`k<%KEx|kq&NKJ_C;5HnVED+%AG8&s*xppzi7b%UV|U?=ZQRdAqz4gY26%eVB)m;u(j$PK!KZ>8<Idw%IVAHUl4nM~`24^c7MlGQ7Rl;*O`1P$EzOkbAA2*xRV{!!IZ&fK<eVO5iv+IH=~wS__h_4ZBpUhQ>Cx&uGLiUzY2+v@BCcr^mbBEFaS@>GmcC6g}A!M~wO>EN`jQv)vk089`S8#EIn'
    b'Qmtu@mTKjuxk_Sd<jYPQ2O6Zn_<1KU33s8Klo!}M{F$#QepNko+R@(^~?Dys8CR=wBFy6f$_FvL!=58SjL3_uy_LBCcJsYxN&j4730Nr@a;Z>|+leeq?#sz?GfO`QfoYjV*dv((&2ySUlK=0^ii(B<HcU2}xXp{s-Z(<u)qrfv=k+UBNS$I85<vzV;H^cuCmjw)N=xyr?XenM9<s%TsSy*lpDV}d;I&qc-AY{p$?TKag)fv~8;vd{wV1M)+FDN>sG?u&cfXrLR^4M-GG`Wt<E$brKrTR3K)IOI!`b-D_R4H-vL45m@TQ_ZA&^$hq0EFq@z4z-5oQLLhw3AF_81rSZ)pMv~gdrYfDQFcTIyZ(%+PiVyASi_)sQ?p>_LgY;sCYsbP8Y$ALkZ)v>@l_`J~wN_|G`@-S2i#t{!h>8P#!Uyqqca2Uxby<Cc|C0?$GM+k`r0?XlYBV9qf>(goEInqu+;DS(Lqs5L|lL=LtU%nmMi}-SLmH#THFKf_nyw-bT*)Go#pQTfG`TpR?Mh#S%kmX`-Y1aavOED`hlGJzsCKoG6XSo%Fg$DNDWfAy;j`JCa2WKSdF}#TB%x<>-*XM7Wq#3B<VlfW>rUv$LX_qWa~_bQFTtI4_%j*thU#aPW!}mY?*AevD$>stD{?9NFv)Qs?$>xWD$Y0p<uqc;ld4JU96q3iwzfpQGeuXdi5a)!lo%J5eH__mxZ~HM7y2wn}bdeysE)(M#()u~<#u(kf2FXEu+aqeSj9vEh_09XTvs)Su(<lQ;#=4Rs&6%7ewv%<8=QNm&`I)!gnb5>vVU-DUAbW=mbFYo6l~C^X|YFv62HHaC6j7OS0XmcJ7OUaf1=)VR7${gxspMKBkfL^PLFd=y8`;4Bf4oI+SqRdNm*-j;?mXBj*+KOKSx?0L)xmu!gKu7y707K7i`P`73Xhr*1x{GVjdLOtRQ_=C1M+CP`3OU7_^xMMEi67v0NwdY;6DZ$-_)do==+c3h5>6{`?M#gc5g))EX3wUBGc*py{VjM2b)kOANMj&mciXpm5+$4u3C@m-`{di&nw_-Lk-TXznfzmVzP0M$<AJXur-RywxwPqgRm7>1&^wiF8$KJ0=QUn-7@CcUqX`4ws;?S8)TTet%eRYcJPwqOhZ8zIHCWuf8F1=ClL|vcC%+s2F=X~{uWGf{yBG?EzkLv+`wF__ec1ax(rVp4tVC0M~4?~!jwgV*F{N$Eti3pworPi`OA)nOF0qb>RG?Czb>W0BiTS7$zkPv@>SNunfN>m<F&_SYmA{z2h*X`JLYzA$`!b-O`A`3QH1zLj>R7I?09yqR8Q7R-o*OrP*)09tQCaI#worL2h5n2hUAaqY{+Az9e5i%N56Eeej?-@&8;U7TJu7l{R32?qy-s2QsVGWO=lT~AUa2=7EEH4cdmQ)g!I7#Kxg2Z882+kseV%vUV&+tN~Z1?hI|K-)E8>Kr^m)%mir?a*JEd+U*8eiYY6n)1g&%Q=nKmZTW2{vXS#SAMcXK+!fvD!qe&dE%7450fn@{FO>5cA|Z8^W4(c#E$pp?d!#?KI}0zf4GvemvJJ3BuWGs%oOSWI6VkUvh~Ew}pPjSuJS=CYF^9+ETJ;S*dOK^CZC$ncDYRsHFh(4Iv^d#xPbSRAtFh)&XdN$lcl9yac0yZC3u|@?z-O;t)0hE${*kVYhTfJ(;h}#aQQl%eh&_5_5YzGQBMAI8v2JK~gh-8H&muV5;Q(HVuwhp_c6FRfV%JwfGpKl6cU9arO9?)<uw!_3-Z_OTI`}f-P;MgsGBTmcj1NQwFBnBajHoHqr6!tW}LJVU&V^9i8i#^%?QPaq>n4xD=(#cEp7b2(pB&a-aWm8Y<KZ(PvH1h-f3eS}xB_WZ6(I;sg;}8X+tjAF%%#F*=0@LgiyPCrIk_j;7XOIP&s0-z>c=&D|t484h~)fxSiDz|pc-<8l;e7*8pFp|>wCF1n?Fw0A>WUHZyJM^*owv`9>(02?9C&kj|K6YXV$9qGb|#xERS@IsjlkDo=a@$><j>WE?r)AQVY@_joml9XuCY={4@2_GMqGk^UNsZF2Q&YMk{;g'
    b'Ew~1d_HOkdPK5>g15D`<uWZ=1n>)6Gc5r)j$g>u;dlVk=R-o5E^eHAsTsEm(yFbs!7~@6I|@hlY$QDctd34vH7_|XW2||z`;hp<(Aa;07PsOWIUVQU(?{0C*nZd?yC>8`>rl%Qbb6}q_CIYNPM<ifXsD87|5{#GQt)kJpbPIZqVXwi&>{C?;2dRJ`x2*uy8~cPntixrN69g1nwjnj3K)<6&$1)5t$k=BzaCto_+|t)@1xwxLuWLVAQKCw`X4onI3fL_*s!$N0%@m=q5O5T3bqaxtF)SCCu&-v^PK{E(P!m*X&t;LofZgB%qV4^H!;%cpks-{yDHhB)2nm5Ubgtic~`;_!G87Xozp1Fu<pq!GXvv+5E}@VhjzjD<jC!R7CTo94QvcVmx+Y28^yn-Vqosp`Qzn+`f9KsD`uvwwqitB{Cc?WfX6mbRT{_BJ{&P>Y>(fKU@LRCe5^cGfVji*v7dp-oIaTGHX`j^{olNah0U>w$zcrftI*;T;^VH(kAVL=9$2YH{p6#he(bqN<I-T!0gt{2{5h_c#{IhN|uEnO12g<O{(tm=J6FUW+YiAhG2-@W)-umzqV)R-dVFF-D66P93J!feQ^C;ogn5zpS?-=i7pZijgqDbv||u=Tazwc7LQF8i6TkQy`Qe-J5uETg&XEbni%-{kM?s2iwg9{L^?6mAl@-*hLnN@bg6W0GiXSBRPaW8WJg!tof&a2p8RvoE5mvGhclRzRG+_B<kK1u>b~P(%Z4uhp}75EA(JIH--aK19UqtPpV~332QV=(+gE8spkx2`iuPm5(UEnn$=>dKk3*QDdS_|l-WHfItj(Au;%{0**bibFaIk=Ba?*R65RXW+4Abe;eY0Fjr0GJ(IT(u)v95iVC)8>AIF|7mDQJXMbgjpmTRjbyV=DyGVy)v1jQa$>+Hu1)my6J3ziFwUO}O#dDq24M4a=2zG0H{7c@M}-?mPFIyHM9=4BF=T3(?G6s0|E5_$4%>A+LU?&`6HI>q0B7##^!D!ic6=x={%ixP+_7X?Zm3v#1X?-xgQi_1?f{5zirrP)<biLgKDhLQMSz-zlE03N<<J2K`;2st|kXZ3@M&LqqxQ2;Qt8DTD-he!HcqL|SYCOY8WT+Q-ECV3%AnN7yMdeXYK}K=5v<c)SI7W~dz-Tr7Z#TP8BzlQ$Rfj%B2zKf7Kky3^~UpkpA@6VdHHy}3vbml*GgSSp#Cq0SU9aCs#LgW|<fOi2Y#+1g9p@!rnZ>X0jk5$d}@A%C-m<XEHeeynRqEjiMkkXoPQS+*8h-w9rIFu^}q7m9V@MTcSRj>^>0-8&Hf%A*wM`nx+BN>D;GS078T9sgOd;h<~2gC<ZIf}HOhWGsE;H*J{aUkDyfIN;jW9UiPhAyz{h=T2S>bi|blCeZ7Dcef?vSmuzVlT^uj+8<U9iG36m7RtWaE-Q|MAw?r9hAu-qbvlaT2c-Y$6f4)ZJWFA@MECyN@~1|jAgaREgQWBo_72uwmNFX^1o?bA+3nRPe^F6+?5bp$Bj3H+2OaENpf`WVlbJ@XH*23XeqKy$KB<BLz0(=5F?>DfmsPCs2-6PQBS1MuHmK$p16Xm-Jel6lk?O1~*Z0{0mismLh7c>=7gb%s-XJsRxPkf8BjgvS!mpS}$!-avJOZG^n2r1_m8-d@Fr7&%Fn^fTqgSvqn`v)<s`IG+VnhtZVb;3~T5h_fj3Nh?i3Gi7aCCR@QVs+WGSN%FG=AdzuFRB|N^3wMLo|0cb9!pS=_rfL&~GgPyu-6)HhS%KNV&>oCZgkDIu2q))az{E(I<@!^d}WUszY`w=b!0c*9XhJ34!v#w%q9Cxv;+{T2y-h0v7}^GG*&Sv9n*(AJ$KUd!v0GEBQV8fbUzwB^@x2>B)Xi9JYV1huJ57apZsq5E?&u1fb<#>6jhD%a;;T26fFEC*$#keTk4n!Rkgq733z|L+opje&M@%Y&ETjdpbw%1A3znzxC#|cUj-w@~$H;Y^)aah<Sj|CIQagF~ZKaA?;<k8x+VoNyVsj(`^x8D3+46h!bPpCs^*6xDlnbkhuMzX$MJKfnnxM{wtCCI~%?e'
    b'p`r1MHAzRqPev42c~F83t`qLrZ7zNsmg#0HJQ;k$VR%+}s`wOy&e)JRaiENLO^IOYj29Z859NX31F+(;gdY*rBp|Q*wuMfL57{NdXR<NdUH(yQIkfTODnpE9s$qAL;>vCsLs*#MoJ&qvaF54b&5F^Tz7Eczo6j0EDzk~E0-KL?i#2h8i8}s;+(k|rg{avq&EMr2hyXf53(plcf1Kr2YJR9_%)B)9PQRxMG|3;Y<wcFXZ@Sll^vm&NJFGrZOTBm>lxdovYy&y8Dj{}l7b(H1jIG#0fb_j_Zdy*fWeAx3Btj!}imP$Fsno~=F(x^j_ZH4HuTuQ$B(UNSHq}!=s!zh1YoJ&F_kF;|FC41ia!@I^#V)=_9Dov54v@kb%4)W3`K|AH&e9-rrBxMrW3<L#7PI;pQI4$obl=O|u9SDd*)aSGoCN&w?TNmCe^Mf^WSU?Ox7DDK4+#jFM36)py_L<NIl3kF0`6P!AuN*b=_TlV!#Wf1D^;OIxJvb@XQ>u$DI}3YL?m9xV`RD$d5zhnxuBY`a@*GJd}RESEmcHLh_6HfVx=?W(aYr2s7N384tQ?<xy4x29{+{EgQUNq<XRQahq12=!TX@#78sLq7QXAj9Dr%gq5d!v)Jzq3V(#37jn+F$EeJ|9=Zz)2HE(Uu3`k!(Lc~=?cu+pcmrnz@<8v~j4^y8sO|8gzkZKX^)+{nPA_ZZ*Z#qzA-9|Regs~-D{2t?YA%1dr8H^!yzGU*CqY`Z7x;f>8^wnGkmGH<r{%%1e2i=p^T28W+=4*_#tj&6cXpuWpWxNo5S-{N#jx8quBqSYna>}lXW;fwElWLX9u{m5jTlpN*K^)-W0=6X%(J9-}pE~BoAI%D_`X?+2-^lgH762N`8Hs3u55Ln2l4yW)abWmV&mb73*PjP~5+q1^5BbR;q^9VL*3J(NxoyM9`hy;G?sy99CW^2#`T%-}q0XY+-#Qz%Ow6u@l>MxItIfOi7ax848npwoD4a;{#6q}o&i*!EX35yzO?@MXutbQX29-{WND?C{1U*Cr6D4*MCby!R3)>Q~xf7pH?rjw<?(UpZs+ZV)tRi1%K>_B{chl5e{<>3ELM;;6+@l1{n(G%{>f<_k$G$Nj5i~W?p2_l&FDPs2vs8VLBKzkjuUMWfN)B+WX@=;QOB|^>R^#ne(0<y+9#|mw{T;=#dF<bJp=`}YaK=q&qFR<pN;kfmQ^&I2C(weoAlBES%U7iB&VEm!Va$06zqgjaZeUl$kE4-2-GCJ`_Wr30!%0(W>vd11Dmn4aWSFSGwk<_9py#0FQg{L2=VSd}Y5P;^8t&cSgG;}Qbgb)+j4bzT4(5CL*IwFFs3Hvr+hlk1^A!$dlYg-DCALSBcy6WtzMlR#*|8zDGIkhMgvXcLi#8dqL$f=#8Qzt?iL4}(HZvG#%)6FRcF#D#F@w4el<6X{9!wpEE2YXOG$Z*!_?t{hpCWV$o{J}Yj?lGozhJ?m*0u*e!HSRFxPH|Auw7_Uo!Tqli$b25)|Drs>LMWI2GN72h}20ls{k+QF9QpmY_`c+7$5xMr#sa4?hVfvjtc73VweG53E=(kK8eGWGoS!r_0)<9u35O|kYsZI|3D<?jBcH&U#PC|b~;jGj8v>nmnZcG(3iBfrRla(ZnY>Tz;*)S3x&!bJ6E?ud&%PY=_DywX2nD#!uxzW?@u`UUZC#X4a?|!$4jw;rIACrtvoWSqf4Sp!?I$Dm(G=#m+{CSSwLNwrU8IsY0Py^lI##b-8N2YF@smTn4QM|e^Ysa$;ek4?34E5L^v6i9Y~s8q5G`UXD$J_1^q|b%3}Tpm8H%D=D_jr{Jg+$*W}H=%~y4Y>XkFpB{)}QMnv)tW~ZIbw2>@bB`lq(f)U1tqYt!i(<Ks;l{KprPH(=V*n|11rCL8n(Jg|lXGPU&_qR)8^4s#xe}LeXjl42$9Pi@sx)R7G%m_SU=9AX%t)k0r3PORfXK;g1eiy+GI@N7I#Sk&C?c5JC5JZ+h`H(n%PKu}ccov&LaTdv8N)23%kP>Zzh8(&m0YxXZ(VlBv3<-@xDfC`bQ~HZ&;lP}Ly5;b59U`DdPpg'
    b'>#s5+jf@*$v~am9`V)zqA^KT~j}ZoYd@I5-qc_K5%-Z(YmzhZXMX>?IfwrPmSkz<5wav(sl|3#biN+UDX)b53XZ|6zebMcLI^^3nFJ*8Me{VW{LC({~usZoHruXfGZ{>B_27tD$OXi~*lSDh43Khd9)FHdDt1=_J(a5LM{kHVVi0BjC`#PEea9_CZORyc7=4>8J9?jRcUYx&P1dtF$S3Nxy!vMC=m&+8}n#&-9YS-V>8dKQZ|cxFMeLd9}53H?g2QF*!ufRBq=#fm)Qe42)Z5VX@Ze%0Rt4?>}an;y`22+^Gp%22KWm<R5Gf=+GI&8|?VXxj*J+o5;#^I)QC?%krwFR$m+a{|8+r(IXCy#t$INb{#4r5jcDy@sEcA%3Nv*onJKVkQMIo^~qB~#s1#bAziVD=zgBYIx#xE-$l;tj>)6N-&2X5egc_AHnvLQMnD2+*2n-!)?TV=IU!<5+vV0bXBc$InR5WFj#QD%an08DE3~W^4$%t_Pz7YP0orN>=vLLb^0J!zMZ6nQUY?k!yomI3`Cb30X?YVR4b(nHrc)QQ{w~l^y^_}f3lT+TG3bb1lr^;K0c;+Y5^BKU*La~Ax1zHuO)@(_Kg-0j7XWZ3r_($anh$E7H+gfrW}>T)7Pv@5YS{evY&DxKB(3>*5i&*VC?x@JU54*EcaGQD&_sfkzpDorMtkJ@;h3mteGS^Ew^J0`M-q$&q(4d%KI)*O14s_2%u?x%?-5?Xh&ldg7J2MXV3nak0B}&EiGqx4blN9f9+dDz1v3N=shy-7h<Cs(wEr4@dYH+Zw@jTL%8uf*3{-)t7P7B4nzYr?2n2s-psgMZN<qb+h4d@WwmdZ^ia&;xoXJuaSz>!}HxKG>1z8Ohs@ar5?wJRo1NWi`gl$Esx0xn)GT#ohGoRt#2J)tSt>%l=L<{<{c5zn9#7T+|LG}019h(!+&zJ?o#6+J%t|!y3y<{5lPuHR_xQodZIdZggSAtK4V<LilQB#Hz*M3>wrZF0N31nOP^$!mD<DPX~=QkTR*H|CC6Wr4smDVp=DNuxWG^+jC8;={p>}mxTlI^2^a$3Uzn)f9e+Z~m>wPhkvQva1T9NB54$!?|I*z<6M|M=z~u?Zqx>8}CHpZ&}wF#-4b`(aFq3hEfP*LiE;c6o85k1nh(#*?rLY4B1UBF|Ukqc<)5-tA(5evrI*z>GEknd0JF@kA|<JvmvMCkeCBW;as*iR!M9yXGUCEj0M5WdI4FLovCxm50|0wC7B#Y*WrM0R#~n6^ES-$Rh=<0Am@$BaxkSKnRm@Ugp|}+rQ+{1|DaxxjzM?`HU7C2LlPi+7IkU@yLi?yuZ?7+Mv~;TwA6i#BY4CA?3b4;EE&CN5r2JX-h`UjNxU!1~jQM*}cw>2Z=kT1)rvKiYE9tT}i!|aTY|c5g`O8S?%8yh-|;~RyC=+0y8I&z(oy}dU+7-T>8VgbPN5E?2QYrh<Wc_$|lJzIlesGQQ-NS`pVilb%RJ6>02kSdYBs=^(h%G?nU_AVDq9&;+FCEyb&M<zsP~A2ybTT^J#O!HH*Iv!NE8<0G@*D?kbafNsedvOA^Jr@zk21pw#hJ>^7l~$xTw#$8;fu3Z6p98JpKxFFM2SM5DZGzbd)w@fw4Y-bQEgZiUXoUX8Dr6|zI`qr1v&kk5Ze=5#FEF7U^e(`b>phP^^T_zWyqW_@C8ADY{*(E=Z(MLvhha8pA?qb12o%96)-Go_$rV3g(3KpArN*c~ts(?uPIyr5p6u|N1DA(p8NL9lxFBYXbQoi@isZgXj*N=;poDp4n{b=*Ej`G8qoxU;A%=T~~!BW1S};ioIo?C$d!_y)8!5^-M_A4edrIPTy1T2ES6w`MK|P=c2vkGsoI%wzWht^aru>Dx75$N>|hJsm@NuNV`TZONeU2IvMIb~W;+AWw4?-gb;}4cR5Ix9VcC9G?#KCoy)wPcOVOXB~uBPx}c+#5Sz~?&Pc2%h-w0z*U&D-i;(Y<6bEV8y^v{nqAR7b<kmt@oLeEc|XBmy?CoEX;@c@0xf;e3<Mkdy+-P)wGfgNbZCRZ&%z{lRhCZ0dbko>qP<M>!'
    b'7cT4&EF8D?TE)F5F+=)f1X`MF+0~QzPdX+bk3x-ZHLj55SJQ{4XT7%r{J-af(F3sX;!Q%W0zAe)&JhPcrMw~AD5kq{LdDYef~xVi+OP*9}Ewn;8=I=-T%2!@(Xy#PX?vni5w(tO$#PT0c*#3XG&=lA9!OT=&U>$SLSCrulDNk-L+xs95tLS@4#Kv4x1;^y@AvSRUKzFYk(Q)s9Js%1b-ZO7eXL)AL~v|2z8{-vS2b<*h%8e4S2CPcdZxMr0!8~46En?=j6yD%3W3BhSa-ID#mdefIiBmOo#lO2C&;fko3iWO&wC)n%;v%P{yR5?MDBX0V11?2fk5g0ZeiQT#y*p`+(E{$eL{46eANhSz`U^az+nz68HUfPCz6VbFpk7!C2H{+rxp)FIE5nGQ#Q(b|ATyYuDk)wiB)05=}#Ulh?G_*vO7zGR@GC-rAsh8p#G)AhpeCYoqGirAnKI6bmFciib_AU?gYrk9SbV0%H{p9tZhKuJz`S8Uv^^)U+JKNcwp6#NX9+B4duT9lQi_2{DGza_PRotB>niC=4y?aMybmRc)dKfxRax`sWyA*&iO3*^;f@7WsydEfG0Z*$nKF^9X3>jdNZB!uw2vA_5-$YBBendQI2;L{9zCGWVD{m=B&F&FB1S4Q+0A>x_#~Tu3(Zx!+xPn$ak|peCZqCeNkFYac8RnfgOYLpeyKGS)NY;aO)(@5>MX&jZ4yYeGh{rMK`|8w&BJdf^~9)5i+u%^J*>&af`^n19)6Wlkec`pzG44d{24C}Hvrmr$Df>5zT;5;DJos3U^<=s7<eG5+CqY7in(aL*9u-fCt{9!0Xa{LOVPQnbf~{xgjM9s9Lt1c+!|Y{mdp%KH~ZE$<jvb}OGaKL8x3IW9zhfkHD*%v)dGheFrxly$80X<guBGs`Xq=#u%PIXux_CPiC)=xNG9s6`Asw<{)m#NK7;u(^@Vaf{9RHi`Z~2Jt5vQ(+<*YOQ3v<v8`E!<l1M<_)(Gmpq1z{733E5#{IR{|oiSAcd;E7nSNm^taLb^+7_qW!~Fkv_h}Ja$ob@E1I21M<MAL-=CiLMnvi=D<~FS%2_~heRzGD9+@M^7_tg)T}S~vueNh7<*<lOC&_2+VFn)Z`gWDJ-8#@}DGjvtq=Dn`w9$@$yRvDkq-sSkRH9ftwIh6U;Hl>j*%J+u8T%T<{xBBr%l&+B2%JsLCh|k^Q9D_tf7h=b{SM8hN!po-ijB&s;--JV_Nr4Yn15X5yY!Fyp%j=&b}$Q}%QTenH@<vE-Ib5`NVJw$$CL<kG&p1|Bz54jKH#Sh#Gt>0`Pkh{t3aBkwVs28uGhxWfzqyc^RyP(%oUIPM&ss^?x`|tN<m<M;lhA@qD16&ExGt>5o!_qEGh@|Q#3FO&j*6j750u!Ieq$0AictVzU4g-D*YkRk&x`xeA0WjTI}ngHxUxf(>Q-!)!`83y%vTQXg`1uLS;8m;n=2Po{HJDb~dd8kG$ZV?l7`f63j2Yf(0R<Cqp!@)#&tHTZ`}c<rjP(UCEZ<kf<$R#?r15uD)#nN&Z?sC629BG*AzWueQ2lsfjh7cgaA~FiXY6RXB1e%Gsrxphn<&9O;P^C5<`A^Pu1U`!2~nY^zcDaM9iIOseck4l~3WFd4*STO3Ig(H76LyVoO=Ww)Cp6~;5mdU0k5kY}}9v~T3WxOut05|2MkGyKsFDU&>HN~PC6ZhLpG<(h^}7kBwN$jlDpuF;u5drO$FD&OGBFsw7L+xi;{t>DaNTublih7}Y<DQR$yJwydI))bqM|E*t>p3gc?_?sfIHWi#krn~{JDRP|{Di4^$PsLPeJQsmb7PPjq(H;;hOcRoj64>&pgKE;#s;bH<5v)Nq*1G$pE%N?hMo>G>EyvI%Z4SEh-%fX$N6dB<iU5U++pHQ(Zuk<0(ST14Z~ky5njS@{PWaQR^Qq0_)ep2VXt6U3S`szAw^~paUmsKAge|!+wC=^G0a1KOQB8e`kt`PTNw`$V?oyOa-t1j7Q@Wgu&rIcI=5ay&8=Oi%O!|S(f4^JCmOKYJ8H6e>G09pP*FEGd{xdN{Ffi;u<6`i(vsv`0-RlU'
    b'J8GYWjtMH@##PCA2lZRr^wIuWscl=^5{oUPtX5DH~k+t_frX*eeSU>6gqoD}nIH7X{0xSVa%_LBD5UginboSXh#?96|D&dd&<z^0*ri0Mki5X9bA#~5S=Af~pU=|fVUCUK1MoejQFZ|C<lNJgUFT<w!b$l{oYRt5gwMOOsy&kB2&e_%>(7U9#u)TFA6XlF-o>=mbd!h5g^>a_0C%c;Iub-o?o-qOMfT54GaZ3c@!p5A^NqwA`FI&@o(~Cc?j#Q-2Y?~`qF~Q*c5hb<O9v3oQ(+Mx-`l2U_(-)l1HDk1TBm4pgY?M?o{WIsHWkPu`rKU?)x2CY(F6KD<uE)6Ec98i-rnhViQ14MGc_cH;ko|=snZorP?{{`?OXI*+MIt`@Q68x$@UFS5xdqU%u$`}mPE<HH;BqQ9Y!ao`jCll^Fwc%5=wsKhPrD)IUSsHTSrT4Ru*g5d9~qwr=Jl{t$Oaku2pNsYxya&_=P*k@D2~R|ic{34Y6HPcg7_Rp%$V0iIAi7bewi;zkg9R*m0hX{u<^~lT%`7@!|w&=J+>6)F{sc>U#8^|#L0tJyk``O^WMd(!O6F&I-E=|=qs*D`2E|pVS?=MLz(sfDJP=~A}qA1lbmnsEA~sxkKz!ZmF!93zcy#+h$rXs4p?GWb!$p!JxFE?Z&pSgTWXo^hP`5B-9?^Ic&CRCM>WU-&ZfdS#Ud}9u5LGqLs=oV!VDRKmF?ecT~5=0s~t^9RW2Iu;eT6n#4CY!pAuE|{8F(20!y~`#iAdc|7{8|u97c_&q&+$z70@Ah&j4?-xzMRRO_}cCnk5DDA%Zy`#7&?JcfAwP`cv|HP!uR%BO@_!$lC{D+thOaLfvVMKBN@)8m;G@Lp4gsbIaQ(8%F2xHsQg9y9ZcqQGqM6)K3v7F;6%H6n!Wf=Gh773KhnA)TeDL<AdjO*4|_@OA;J1Mr1o_^yvVpkB_Itz+*-2GjW0?wb4Rx+lbtR?|>wpVsJPNcz%njN@T$M2TsT?6Uv4W6tRmcj+_{{|O!7F2At?{LXJZES{w^e=GhMtao3UOa*@9RMl7V@|!}+2KA%CVQ2NEvIpMBJ@byKkG1M38Yq(IjRBKtDfXn14Jck9E{`tHkkNDoUA<u%6jH}vv~tbAxxfTFS|0-sr5<2x)_vgQI*Ls^+*_kXQ<BIGC-Ao*dsx-Yt%;sF6Tm7aBn04TDzOT(YD<Le!}g|cU7!3K56U4v>^JD?+7Z95Ide!5I|AhsljEAP=SVzZmZTZNdbG$`pSey0d<S9pOewu;XLn{p$(SyHESFrkf>-u9C5KxH%B>9j)Fdzh2oM(HcB0>rawRX1G^)VbarlKwoYAaN!#`#$9~^D3_R$2};#xM^o~1P1p8rJ(Z@_5bzdAnP;=_HL5rX4=_tcLZ+;C)*&V9il!SN&&ho$F{3*;u~!bXh*ieJ6|f$CG_lR3|!C+hU~FV?slFu|D)geqCheJV!ua*9d?)a?Cwt}e3?GdYOBFZVR<tR;&50pC%cpzsr*cju)}9^1*sxb#;W`oauEnd;qg?sZW0+}J3;IC0Kn+8=QDPL+lD1^a5Z2#Z6neOeqtSg|pr-B-|z>ct&AlBQ;Uba=#wCprL~x8$hUC|};g7kIS$e?OvI(+eK!mCH?oH(nMjB$QS2+|sjQyfu&{MGB3TR5nn*>1t~E*Hg~26J(AjwOvO0sSh-6K@^;#2B>F0`DM@+1-Lzhw7>0XM^{)syDa=z-3EB@w_5A1ryWa%00Q}sEF+Uk?9fy_37=0oPJ?=`cp;9lNmw=eN2R!+@kXz{`ot26oPdw)WB9h`xQ9wxq|tT(&fi&5neMl(b^T+VQ<O`1X?P4f>ZQReSHZEl_rN+25zOTLf~}|GOmosm^la6<F0zInq*#bZ2G$=Bm=0HLeoPHLSCZ-BIi3nDIzLf61-fo$9RzzA)rJwTR}t&mcfO&LR@7o*Nj+v5rm-9|D6Yv>I;Rn`6IOlZF9OKXj%AS;Bnw0uZV0a7!I=bFGVN;ZC<&ucEc0&Df_-wz{~9+Y%i0kCsZd*Hkqv#%t<cjbM!5<ZB4g&@DW^qB$isgb=;g#*`Y9G8Qd'
    b'q_)$N(rCFNK%9XUTeZQaMq!d{cS?<~n^OMF+6=c3w37_iT`(d*4Ze*@4Sgf7zy=Ddy*lxDgpczoGt>8rAzSh6w#N0wr%tbSlrw>&V|+!wsh5OHt`Om2Yo!FNkAB0eI^6E<B@UKb`EC;?atpptLdDT8I4V_It}80o)E<hLFtfYct~<r9i>4?X&NgIgsT40ZN|TAS#)>$ChYjfmJ~wIK&rC*<4EX=@cmrP+i4E?3~~or*hTL2zk498w9KXs43f8@DacX2gz-4u4VG9;_!Y#y)={D<`c*Uu0_b3{Z0rz!z;hG2vrb30QgCjDM!?&FCz5Sl%=*YBu*oj7cyzLS3YWCIfPunNpXet0MONk^Za-sls=sZJ4=RjYtN6NZ-g8iT+`rGRrmkyGUShX)d~d5G2XIke?<Cn>2_yh-FXX0mn^r?j!9$8U&!tc7+>y|!#G$|B+Y6~_;wfZK^D_PuMi*RH;Z@Cj<VyE?Uw8Z10YL!sF++6E{75$(__m*Vza+2@*q7spLKTyF-sTMo74NFX+E*b3}^kSy(mDZFDnUxhqjX|f=kc@IxZDSaN^K!+=>AE6XHg+rbxXXyv}bA)#7v<U~1r0tnKTfpy~2!Cy{O;$tOY?dDo*?6IvfSU&jqde-W9kUldiR16Hb*KIp7w^WM9mbRZFt&(s&8L`&g=?iuHFtJY)>3(c3VxRonNCQjc(rP5ieo!Aw1n(VLa($%iF_lvTpI}NbUzh=V69REwhAaFpoRKg97Ze=R&HNcqvJqs!DW)7@T`^1w>y#<CJ6r*a;HF1X_;TJ8TX-;wk?J(sf{TKg9?f@_4#6p2qakjk_Jle4B;XrPk>A5ymhC4g}L}`30Ds=tXF;;}K*H*Ztv|T=w!Mu<qSsmp^DC!!z(+yR!t{G{7{aJ*w_4K|EGbt1-?rYEH-IwZv$NE+#fOM3CHwDVIj_X$TYbLdy%))lYGJ3WD?^`osWu8P8LA8yz!4rR_Pkmm8X0v=lI2)ErfeBWO6GxeBuv#~xuP$-Utxo)<!Po(N|2dA;z&LUy910SeBJ~)yV!w0?$J+^aHx_P+@BDv;VGXwqg!YP-v!>S4C%8>7`A%w6iC9$wehYMUJvjGY=ht!|Y1Y<`eG=HKq_m3a(?*f9+X6TLi<`tG4U6<3b<^V|zNa9#p_gBbS!TdZOW(gUa-Ah30Vhw2qMLqoZw$x1mLVh@%aYGk#FDbDW<B6mPV~P05l<p=UeIPAGD$+kDSoFm>zLyF@L99utfP~5rpBWdTFppxs1Joq|H3*x`Yjc#-;UBX7~xE08hZXh3jcF1zwjL5)vsqd;g=thhsaf?=3pmU8SHGl&_Hn?eYwu$>&2QVlXzrPO<_^)!3qn!DV!@lJxqHUYlO(UL)`)pTb>ehLUC6PQM?bAm(JKquFEXftGu@Ff&ti`{h2eUY*Kq@wx`&6GUjd8l6=zNn~FTEVv8};SoE{7hxd3@jEJEf2lGw0yI;rq+1*gBg%fppnGoA^duFj+1d?2|z*e$+jv>)Y;=oHGp3Kr;%c5ugyyb-p?wYG|Yofp?m$3<uuaG)*mR%AZ1j)sk#l_A>Z6kKLFO?*@A!qwR2F8w%J|+$*zfJn={~l)P+8Uub8`TUbjQ3|?J5B5;h-KSX`%xwS@U`g_EnFXSt91dBOvIGQtldLMW5f&h*B>Jpz$`#i*FScii;M3>qPc{coi>6NZot>7tdq>l`JdMEDCE4{x^X?d+&S*Easb_c(SGbZJQE^drz`Cahgp0VC>$c3J=>$4$r~DsW4GQyrkMcxTvcs=#N`T<Q3O{6y_3q};DSX|4>3V=*aU%9lupk}E_s*TLVF}`M!1ubSHCAJhleUZ@T$|QKGlXW-xOLu4aF{E2|CsSBLpMis3rz3({X~vny0W@^Zzq&P11pO_<XW}Zi41*EEh+~o~&W$;?lN9x4{5^djy6aIJCTzN{e)mZ3PKTz*v);aIR^dM7se{27BxN_Bq*CPUTAqhXS{=qiYV!z{v9Lgq#tWBxITN4D}Gwr78BRABH>v5`?eU3m+L}6^^^f>Aq?k>%zY0Th_P}<HmKNR__h@Z=5o$Wmy>0_Ym@e'
    b'uoDo6M&z;B;o#}KOXR{IE$?^tgi;OVsax(NV-C-`mo{w~;jS`As_KSFt0<jUhO^VC0yiDiU-ARFllB8BE{IPdRB5nTSmrF4fa*&5$I!-(Ya?}?q3#C|-oVVLD=UMcm+%f-Z!V8Hykj$H-)SXrt#c=AxD80rqlj~KzVg$pkSyx<W;Teo69<7O9PnEz*z+Uojq^=4XPyUrLlkAGvwa&!dZV#p{iw^B<ZE>3H?wpWUKwPzUkJaRqXtb@4&=JKMI=n*2;RX8THr|Ai*FK95Bm8Q)Z!NQ8E8=-J_a|B0k52yJ7EWPzlB!&2kF4TC<cvv`F}W(j3k~s;`<gCRQflfyZ4L2HqPiV!DCDArLAM8M6k+9&M!-b<?J$FL@$uspe1w2G39Ckm#_%eoniOk9M8VrWtGeKRS33=%Qt0=S0iTopf@X*sae`km{e{^46{Jgw+`Ebo=|sCqQVE<BWqy(Yj#uA(}v3M5`tFDbuvf&*V}@J$n29zu<<f#5}<MMdzu%z@~abq`FDcCiPRJUa8K$T1QW~BUWWVU=9TqnwcAK&7)a?i#~idc+JWXX(2mFlN3@jJb4|s8lhvguVW%@FE(ey3mc4fn<f6Q&QoPt}CuwDgTF(jVhVmXEMI2eaLP3e>h@i@@R^Mz*F(@`>9s2{0h(RKC(FwtrQszp(p;&gJS){N%W`+o;_qth`0*O3x@H7Hiq9&-M#c0Wo&TfvrSX-CkMW!*;RYXW9Q1s)HC!j0M9_c~iQt8F}I#LNW%!g3@jP_ddJm|^z5rj+(R_WZ4m1m;+QJwo{6`zl2cC02JK1_jrFt0bht)nXB?rJXov!~r)SpE-XjoBL$z+CTbI~1@J3K{(nzs-6m`U<sR*|zD<>n-Kv&gt8!9{l^|mjJkhc(#CeCPr-kYJyv}<!4LSwK%V4E6NKRCl!3uQpn9`%my0ygpC9r45UIib!J-{WdQ%3A-ox8|3u5CNjAJ}O#2EfUDZwOot#fXF((HM<E|tD=CXROS(e`KEJuzn7a68q%caw%gKQQX^OtF)69jd@kJ338NWNjfFYYuQWa8&0ojSq?WjCbmx{o3VUF5Lq2zk0Na$E0zGU~5`#OHoyg9#nbrQ%_MCjNt(15mm76)w~m^_A~$I?`)tq!oRG444|Mq5tjR*_t}p4mQ%KV(%p4cUxrjf0U7eyLZ--F#TTyO$UrdE7`2sVW5^9(D|fUV?3rf6}DGWn}v6hK{EaK@Q$a~+wO62gR3745Ep2cxx6YgTPk@ttmO_mUF`_h!>iFL6OQ#x+%Af1E?0IxMP5(NjMg<Hh%dO>1U=jeKOv(ZRU?~$V`V!gG3_1YN>`OM>Tw8%kEh#loOUHz=X?zGb~N&TZESM{2RbkQjDB@pjtAA1*)uX#s`32}Qt6Gzh(X1|U?B-jT#e`yHs^hV@N4QbH_bUQx~B5qys9}#if`E(5}J|t0Mzft;&uc&NY7TR#&>^F=f)4`Hm9#_r`IvuXc$B?S)t57IS3qnzg}ob;uf*@io~{O4=b9v9=%qMcQ`6|i1F0SNXb*m!4iW^x*v=?Z0p}Ly1=7>CU%yK4ds!R8l83Jp4u!MA>7l9*L>;XJ)Tr0R<e?O+zW5BGgI%-o4A%`%rQRPXJ<JDj5ly{`!8v6v2&zG1bo<Hiq9MUTL4=qZ5xL8e;PZ|rBFMT+HqjO;dCRp^NJmtL0SAX4sO8+8W+Uw$oFAdM0^f{&UWT+)A_{eeFPt)95(qu4m!!fRKdJgU4GYhkp32WuI*iZR!Jmiq?u7V&(UFE+V!B_Gs4hYMbI<~UAj)z_ahA~SY=kRQCwfA17|FMm<;X}VbD`s6z+3T?DDV=70L)-Rb-r&(5|+=HH!(_#kbp_J>>K3ON$vVj`2FlAoV}|{6TtL!9IulhWaXtb3&=N@9aIo-oc=f91$(ZkKA8ABIUvYAGY(>PM86>m>%7-c}0F~o_9X?6dEW99G5C^&#-xI1ENGRh<ASve)dV8HP^vK-8;i{6_)QV!k^Q@X|QP=F=ZBwU{6)MzNLq^O9@RSJ{du~()M(|&uR4z$H1rg*&|<4!J$BW?O?c76yfL%MH=|v`SY6j0q@'
    b'`NKEmPT!Op40=H8A<i6k_NX21l45Elqo*IL5Rsu3;*fJde%UV0}pdEK4#ur#fcd{*6FKT?Zr^3T~It|0!>zeTraw*zj&LPzV}9EDCzN=l3p;_elCuTC#h1hC*;TA4f+x}>F5DeX;X?T#yG2k*g9T(rl2juwN;U3~+hph$AvRaRoxbPqVjm-NU{-$_z#r8Y<7O;Cp;SlpZ14@sB61oQzY<M6O;{kd=mhL!0C%MTm#U!384Hs)jBUSG5f_TkBOr(T<tQf5RcL_%vLowEckDgBQA51=i?QlB6vDRPTAF{secji6C@cK_5`zS+GmsftP4DXgA-2E&v~L7jY18uyBhZ*9O^(#a=hR0^Z-Xq)oaETj=8NU6Tdx^kJxcMTSddT^RX_TM8xbT4#RV-uRm;J%r@+b|#n#o-t*RN)pVhRj`eT#~v0{~?DmKKm7Fw%jScwrfkmqhO$kle?v4#$clL7~7%be?R-R%Yroie|YN}9l#DI`$*-K0J(o5MRmOY69P7ap%9L#I{hm(-02M=rY^AqJ_wF`;@5ghP{fKg0a&OsV2)~PC&E~3CJJEPfe3pWD+D-jEyDU7ftV^~Pkno25Fm`Ed7r)sHJv`_yL6-#z4U9Z*Y<+PLQUlqF-Kx65I750AYE1f8cp40^&D%1xcz%9_y9Uc^<ykWxpldsPcNR}uDkNL`3DAr?(phH;^VVkpW>jzuiSP|Mnv@T`|P3YK@l9zk-r?GG7~!wh~_#1)}KkX$*RlwS`CCjA%7*?efZ`2Tyh%kQ#F?1;M}BCcypP@r(dNbE}9dI`hkY3|Hx!Yg1`xI6XpAGw4?D;zsTJ$xJpa@UHc?D@J-tMQkp){lxFI&oXiEBp=RoU1o~$#kknO?kT;U1t)*@ZI6kWE&|S|wKA|(vPG=L{Y%{0@mZ43}zLY47ut2lWhl0KNyK<KhWNo7UZB*$Fgs4}Q-C7N7!R?&<&}z?k)-RsWp&z7mO})F4j)<hYj7zF@6-J-!`$GVbPL`MjM%k0HeZVlip}D^MqZ%_p!SD4;xcD0;-Ng0)<m?AqmC(<dhl<yIZq{tT;og?mpmtX*E#_DmmQ9zKGMObd&@K2&9mS5xHj5@#Eae=J+9;->3D{X37I3Ou@X^YI99sZHrH%)Mfp#s5)>1?_`UTSVa03YBecA4`XgMne3L#D65@R)fifIn;4w(JaOJ2wH=)xW|Re6_PAmcUq)<+NBgoMBCz6j?)n!h}dad~Y@MMm2*hU5J!Xgi}pWF=qfe9b6<NvLk1E;R^)=#CPHi@sWX(hRTX0G>_a(^tSh)C0JfX8jPG3siwKGw=4oO>-|_rdfNRq(#PMyeXTw=ybyzdzZ(xlJk;vb7n@>BnehC4Q648tfyA6%x>*g20l><BZOOpYBgLWX;bB|j@I|EnJQFZl#9F1m8>+e=V&VSCL)|wv1I3%#ZKR0Bq{zd1;;q4A};k5z&0~pkFXLq7fn-dyu1e_9Bt7!3wBsqh-{O2Twn72AvnBsj)Xy+10puAXhvn<{-8=4Aa%YJEg6>Q^l%hFRob(_Hwxe2{(D$xrCUBKc&Z+<QcwE;5#O4)b$hU?;M`K2y75Q0*r`ig&B@FYA41p_kR#&sm-bwoM&lAoD9zchzf$@nOh(3Pj*q|u!+7J-3j7ItfF5~S6lJYz8h5F}cv`$EO%qOqp?MvG2KJ@8#OuCzBp}Uvf|7|sGM=977)SV%T8r>q;J9x&HLC~s1t*QR93=_}ysiQkQeZ!M4fu|mFM!)|fQ*YWL67d~&55tJ-udW?ve|K=B!PS80nQhOfKo;lv@U0$$l&&4k~$xq`~DA`*xxPfp{_O}`2ijc>^519i8t@j7Vi&mCmBQd?Bz#MLTLF4V)=P>fU13yQu^p6>YjtR$&+&RG#UG#u7D!7NKhi?Z270$F<SDy1$@-tn*dKrkPLHgq;}h`xw!brmm*V`5gb{E<tcB@8}s84+D?_Bc{|j=XQTeWV>apN;@s|UI<=?!*-`d9$lY`f$?hA|(a8(L<htyOge&tx0n<;nyP&zSIU^I)I;ts<J*R6B-Y`CXjtwE;^O9<lyUK(F$MpfYLkFyfGe*^6>'
    b';4A`T@I2V=H$suFt&*<NuX%3q^@xB;j!m!#(9sgtrZkSZ{Uv*6H$q%x)UJz{Eg>NffN8$f!`IW85pBWSW2KXK<IB}O8xe4JtLpcHu<rwPbotQ7M#t-CMC$4j#YX5O1Aap(4x1>Gp5(GE|k;j)W9T#7TKY#;efHB@RW}zFLl2~&6vx@AxZnYEUx|(mARg#7685FVKm5quiE6GKE|m$^)HC8{^IPCdIBt1{csH~AiJo@P<ZJ1U+zY?kKUn6Nsrw)_qOBmX^-AW=tq(KAuisS=MN*u7wXOLO_`unx#W*JOT_azY}=Qv0t@A2kl8|#s@&kT_LI^sc31!ocoWH~AgYd79t%$uzWcrt+6&+P$5M2kk5Khoz#1XepIxNQ)J%NKZ(#@d(>#;}_k;MQWyt9t`>T;2f2^PKExk<-l~qxQhoVVEBSba>jpE@x=wd&ROib*<168FFhSEum+$wTcH0x^0Nall}3n$Pp>MBn$8+resmHxwysdp=%n>5_M(mu?6fn7mez=sYMQHv@L3vSprYlRx!L#0||p9}esz~x1Nq&hHs@e0u{ynJf+%TW;DaIkzSf9!To^@&0T9Bs*tY->2=0HExx#JMG|w9QK4ixJBlcF8WBbFqT^2+0OERPj9#5Fp5*A07GTAx_u`zzDusiYh04uk9@LAq%?*@y)Ch>$AY|dfK4%706kNcbgFn$pbpYaA%U`VUwirxcXIp&7mKir=-*(U#-`PLTL=rvj5;%@W%t?q0(g7zD}|o)?m1j(y$CW3b9tWiF^GmYJBd)Tseo?@X_BWcb8d-q^345#@!m<x~7A`F<ZcEkUJywvf`SJ4y;y-QTIpWQNPr%>~uCIq#2s6X#CU5jeYFeci?+aSWN}+gmW+BsIdQci)tDd)2s)IM`YV21^3=vfa+j8nbOJJjeeHZWl^&?*c0;8IZfmdK@4p`%ra-IuS}V@cwQndv35>-WrOCRJVgaosZ@sbEiC<tD)Tprl2rd#!c`^gyx(V!r2J((?1n(AbMP3{3~VrHw4Y3&L~sg=$gv+MnTdvo@_MM(zbcj+-gwqRw`Bx#@D2D~cnbWdH(N>{O^6LZxYnLf49B~Pq=nmb$&v;jP-|yHY9V3=cA>T#qZ9?U?#KQ4OsM8#zVaE(nE`gTQ#<(2heeb}A`+Q7FZ_P8^9dhdOx<C~nQnz9B*BR!rWf%w$bTiVid?<Lx_0hZ(+#Xz4s(bQ6;J=V=8w<KvUG1uh{Rz5_lOV2|G|Hb0par8<%q<kB=N8Mam7V6uAHGg<}z0>W8NPKThI%lp`RWmHUW#&tCs>=MP+t&f7zZu>62A)wh#%nU(Xn!rF%4r=>lCWcut5P&Ck1NCQ(N1j13N2(5{Y8lX^KqzliJH>WdC%C+x%2T1XVy;8nRqtnBMBt-C`*NW#V?_*-s`8$^5Hip%d5pyjQY13<gCbiNz_+JC_tQDnK}{j%0vh<^qF8d1&HXr`b_3oDOJkNND?%uD)r3q&VifwK%x5TO#Ty=kVc8P58{Cq%kY(9o^>N}Ib#?M%#f+mqhPP2hJi1SdY9vhcH}Wm81&A*r=F=&59P=wn3B!BaS5HHfyjlf%WSu`PZzL}Mx)`GBxa-Np7pKf68tF6v};xSdExld)l#qU}ybc8}>`1An}|TAw3WO~3DwTHNHIYNoJ41u4g#x&GsHR+eX#wpwBcf*&I1?U*Q2`y6aGNcyoSr|08({r)VqMUn{nMQ<`zKrBxzpxUx0J>>yAvBbqPK`Wz$gODR8(O4I!h+O<F4kM1_31MqS7!ajR#yM6k)LMc4sP;S1fY=28@)V?;*97~tjD$%gtY{TgzdD2CsHv3X9%KBvG##SKh-20iR|P#$MakWslgJpLW`F!_T1t|4D<$2Od^XkP>MabPa6zq!`_nIy;HEtEVl5i8sCgAiJw8XQ1VegQJ55$~z_C!w_6#A`3XkcQDa>;EI9wei%ufK!Vo{Hbx}`XDB3bn#p<oI4OFzy+eu(l1)0ymP2u^k>1Y3C7*VtoJ3q*oV4C+yQUeBJ?m=PHNP?@W}VWpT83x;KuWgMq6!5a|?6#{Iea+Yg@3E1yWUx;$!Azwi'
    b'^UOx5(-V#ZPJVuR&B?~w)c7oAY-MZ+t@P$wdJK(ES%Ktw`|0ht}YZLr#XJPAq=BE$LZrF#k9ROx4M<Oy_eOa#-i=STSBLK7|5iYgDv216Sk9{D6er_^{VD4K^b}+NjK&XP3+^y7NJiq{rj@>LKZ~7QC!x~1?0G|#&E|wL(gEH`#Cv3b!GlXyH+(f%s!Bv?XKG~Ib?={Ru{b<PMOYUfFrF$3Gt_r|)qHpsdQI?Glg8e#Ht<Ti;#NkD_(5*Mpq^D%lFKTRjaqi0%8x`=}DU_N;QvEs&cyS=aKhC}zU&230X^3yw6fi<pMJ-@&6IrI<Z4f|?SJ%@<-;DcUM}c0A!^j6ia611$Rt8gdP2QJCBm<LM-%b6TVjuos03%`?a3+J-%|vQ}arh6Z?hbsNL*R?KQdqi(WA|B?m`IQG%2f^dEL9A(?GOBDtFamGEE{H%1c|AbHQ)dG>u@ep0vv{Z(GzZlx;wMC%enxxms}pO0Na5mVvqU=%a_4?Z4nL4a0})Nd!M`>ps#8PndAMd6<WgVrSb-NvP?g`vS5Atr;?iZgCzv3>7Pa(gbiye^*vW4FZ`LmyA?jdA9)%=xe(MOLo6_#PO8nhHM}$yTG<n;g}gpIu%>A{2`nC5sW>@h=a@0U27e~}y(DyTzx<XCc6QFts2o!xT?Sp(8|DiRc~kDp#W;O>HHvrfp6}Wj%Hfk%c>!eVi4lW&6ru4uj4}HstMEPFo#c5v6iLcaLI{V|38=p;48)N_@dZsAGPT%%cW=??n1e#gxSzvZw3!(h7|!rV+?atm9zaF&*a5%?XIeg+Mf0$~UH#>fTe4KU-UdFhhqd!6e))J}ggXIXlKBAA>pEF2aGq8`697W)raa|F5p-ALA+NL{Q9Rq<iays_;M=mT-%0uia)$HmM^&(zNHmv=#F52ep=MB&baD7DQ`k(dyn}OI<)<7K>AEemEX$XST%QN;b1e93h)=VLto2p&L04VeQI7qUjP8v;Gb(x?89Y@}40)h~o>Wt@dkudW{Txzgc6*TlB|9*ncq~BqJ<5gDjoM``%`6TDDkcO9M%?Z4XZQ45Y2SYLQ@pJhLTwP6&Vc-qh;eJzfZsQXD)`TdgMB$uQxiEfn&dLtC-N7{taJ}vgBK|o(rNiD+O`Ekz$Be%(6~qJr4uL!6&MHUs!GcGjmU68IawRYcAO$f_b8u?oPOZ9({)OpY{2RGbe%Cvu-nYvG9czlKb7B*3a3~I0+(HYtLABu@5N%D8w+*vvl!{zPjYcPl?J)qV}Xk)NW_O+J$Zu;ze07XfV16aC(gkW@#1DEyTDCVWanfO2Yl6WB<6qi0v;=PT5$}Ry1$(m(ptYYoQUspq*$Kg3=zMu#mYKLx(p#eOsN71KyCX9>lLvGdegqW=&P()*vAO%Ll0DL6OU#bZwc?2ZbgBu{ymw;W~mv8y2B!<9JDHpf@mx5vEGdd1j|_94zo)X**BaChsqvu5WkQ4|DSp?!Q=H?c0Hsdo47h#(V6K2);4vLgb}FtE(u{@K>9i&G$QF$K!m4bN*A%d5#*D?J7d7dSSG!iM1(8QvZEgEjGpFj)k5}a<QI|yG$(4M<tk+idl3C1jGS|H-rz+@*=Us}%$W=bNo|}K0y(Dv5p*g!QE=ZglFeXN8ZDG}2L!6&CR?k)c$>+S@)WZ3Q*l0&u?L=pOKj2>^Aa6;HszWz_T+Ei!tS(or8Y!5$NFWB00?ocV_!E~+lQA*NZNc@dF?Uc@maN_7YN{@L;33d7FP=5=gpiWh60f*a~vjl(MIGH&4<=^qBgAaXtw&x)Yvi7nb_VXsha9mA%%UNEzd#A*bVoMH`S<Iy~GxkTc?y(+d0p?q%VLeap&q-w67!*_*IM(h?&M&loq^IIhP*?tnlr(gjWzG@>~G^^2e4JmKVldx9gQas2M`5{tsO3?GQkVPf&vYOpktRv4WyMAD8RDf{4kDiL~WG=Zn`_aMki7buOi4>3uTJj!)$MrN!2Ei4Gl1wXRd7q>&E?@!TaYS`-HYcKNv|g1#q=r?VR)*%SNE1?WZECDWPbh#$d_mxjmf119zdfi_FzYLY%_pG&ueHI8azkjKr~?j'
    b'XveM2tN_B+67QZ|pm6<vfUzE~Mr^;Vzdbwl9Gj_3R1v@Jhq13P(F$`ys_YY;#=3Na1LKU&KoM#(%S#RpjEp0;^~8wWRmv!<g12X4McTwy4uK;eRJ88P;ygM&ePSuIoV(Yva^w!sqE`i&<W%bwGo2dYqai-|Fh0uR-F{+VAMMUE$Nh&DQxJ!%(d9frC(SR@;27ktJh?iG+$$<dr!9l}Kf=ozVE*NjIBV?m<FNae3Ka;f>0aB_?d`o~g#BplV0Vz_tDoaZLaaI5#Q;h(e>{K%*9@IrvB10MDDA0D}KeUD^#|24RV37x|be<!U($#+M^IdtDQ@<Lfo-%7ZoYR|7hM(ZkGkSF73pn{6{>T_+lI5g*?~=eYQVBPU|zE8-A=dGPL`YbN0Susky}(*%;>E1MTjxdBgULl^x_&0+F&&LUdRL|8@R1WZgP*N`%+idyjgQ&w=zyq8O+tyFj&jzJKjNPEgOSrjvQoFeOjE=9WrFBtv+k-l2ZL!XOiiexXZJxzH1dqEm2ncRcc9VpW@>WGmqLYVA!t({gSyeBgkH52_<-r_XinXr1EN+cFd`|?6FU#Vysh3O?poA;FXLBn)zl{Twa{QYMSy?#7xO8OpY*KIehU|aiO?**}aCfyL8GCj#xw3gHGcX`vbxouDpB`A@{*6;W$eM5`;vz_WV34E7cWprUU0F)5Syo9E2NFLHqU$dq53AvkgFF6P-VX@7>9hpv@%e0d%z--RaZ_k(Qf?HVl$HbUl=~*U0fF-ZejcMk=P@cWmbJTqk8QtZg&_kO+t(#R6FZmi{4nM=Ux2dRp6R7!LpM$)dS?VCa7}j>e3XXG?whIjtloD<%@eToKC7~lD2PG+sPxLfJ($B>hVCPO$4fPj#mTU+Zias+$MuAt~l-u-37Sx-DJ3lq<)$Eo*;GhgxK!~m$rlmC!f}x+H2Ud~`kWWcoClJH=*(I10f-J`KLx7PGIJQhG{259DJ&VACjk;?ncInDENXl_q0Vb^}`SCiyquhrs2~n?M`eyxIgk_-z12e(ke$Hm#u5{_fBqbJ5wVczhkRsm36Ke)$#N7C$w-w6dzs?R(=q32uo7pRi*y$%7(dtZX)4G7f5J?^+4UnkECwQArtbLLJzxlEHgKagPJ!O;%Zf+bHa>mHYnzIo^iA8o5w}S-~P2ygjDD-3Xj;T`<VzN13#tf6MI?IX9r+Qb__7M<Vm+m<(>WIVqQ$J(<?*e9G0$P&+A#ga7!xlm?8GXo^emj8t1%PQK0OpPKt$5Q#?yaFaeVjJb)@sw!7(=kC`_wVuuz{kBgVIEeL^e&~`pz0wX`p0^*M*Gi2$CCiKPKlO+?7XRhAcI5VdmDql;i?7=*Y?6H}2#)ISF_+H&zGrK6mcI-*^3IH2pq(#i*82XA)nKM|Y-Xz`?^h-`>iQ46l~pFHb#bv0+X26v!WQ&E$;{)8L_1xAS;~(dWw1^$0fn#kcwr);uQ!x)rNurtA&EYm&7hp<HZgsJ_k33kWtrcy?bKMI^@zY?=W*Lg?LCZHc3f;~t!G%;gc=!ZSHzpBko9c*oA)!UQXnSN|(&Y5Aa9?|}o2A!HU<m^01wYKhm*ikddY{6AOj0JrLd85+VXq&`Sp5i+Z1Gr(8eDvwZsm++gkI6(Lwr)=Z$S!H7`%Ip}^`93g#J#KccB8?ujUa>sE)zsh!@E&S{4Hc9u*950g8*;;fKB?e}&D0OQ*YM+OLlcjm{!>g?!Q#*^UTgV%tx$iW8Z#PkJv;1(Q=M5*+^p~RbYM%U-B&{MiK-|6I4cJ{aFS|dRqdY(6<ak+3cT7bSxsE*ipGp}_i29d*oda){)}lX{%p>NWB-sGG6TDgE*xryD(kZl$!5~p$(=l6$w(92a<3|;XyqU&-0T7Rhv~&hl12jvfTXN#!IR_?1VttLsLe$h^dY}KS0nM=p`lVh#!ab&u(7yf;z~d1J?ti%sPlZ|E+b70Y_OTa_jan&2hCq~CR!Akf2&-OC9}Ws?k)n`)b?wGimlzJ0_@VL?^buD^mAX1xQ%=Vfe!3!0=ztZhk0%K9urhG|B=1e5VZ$g8xp*dFO?A^DIK^nLM~^Mi(SR3'
    b'P9mlWmvtZgH845Cd(y53cM!Xah12ZjyxoYf!!~S-7f)IXlN4*GDI+xJYUR2+Ga1WM*Sj#~I1*&SqwN~c#g#j?`G#>Aw%&E7B)b8ON2o1CoifSuXqC&38wbg?bLXYH=I2^bqal7zX8!CWLwFQ|Er3DtzK7Vn^k%)w-#tmPWh(Eh=Uzu#pw2}?8#bhI7HM{%wF2V`c3XB5?TKJoSXz;2mnrOxfM=I7cQRlqb+xqVKc4LX<F4Ww&y2%6#rE?8zF@tBMyV*U`U->8q=i{S$B1e1MERb>^{-<vmT|-J)dj<i(Fxq4$a`iS7aYrbu(w$9%~X<Q5yh{{Ifot-sEzz9zsE?OeM-@sTIQwS;XW$|3N-pQJk<IcixNqpyV#S}>3UoBRl-8UDDC$GTuCuRc#$t{iCp|*VTX({yfwB|j@{>#Me8ND=E1h}n33h`Bst`ufJX6hTO=t7?5&x~7urv)XG0Ps$b`Znaw`JYI4pI?06hkMSoH_08Y~Dj;qNOa-~)njbHs9$tgMPHfPvP0KQtSr42frZa0ThYJtJ)yX_Eo?-e>9LA48rDM~sR-JZE!qpj7#bO%OA|Y)+`vH)ZC&x=xAVLqk97TF)HvBBys+2baSTB|S{PkawbMKM_+NHO1^qzCa!}8X3eKErwPyHSWI*?ogD<h}<mvz^n!l19j@Fe*(WAgLq3amYcX+iXBeI{%Bq!w2NMsz#USp5vd?vH>wGaBIgW{zQ@|epIRBERhWR*(RiTm$7R$f76xzfGdoh(A_OH7B;^@QkL%X3Y>K1!0YP#K5Hlx>vaYsHYv7u%UubVF>c|p@?{X9>G&Oe{(m>~ORNapDy?~yXq%{RlnZL7P+{jn?3n3p%bmLFg5z4CB+4Wy^+cb2&dh{qvS3UIl#JD}|HNmxaRtrS(e<qEPPRH4&m@uuR**fZ3d`hIys=D7QrM#wxkVt3WW1*{d-Do;F{Z21=J_7!73m7=!R;dn!?4rqcP@A=~%;gt0OS@_osUA`P|FOIe{X^Z`=-HsQBIZ&bU5+6#?n*N{VOn}^KXufcnIDee6-=t>$(>(rqJNm?g`g>d_pbmT9GkVaf97Jctn}4!NU#!`a#?Gkl%)IAO3wM-V6cOR>m3~ZU7stl7|xhMG3l*3-fVi;(r7pi_bM{Q>UVN3Erp@Q?r)t)K-dH)$0PxZ0Ybv%^><aIPXs>duf3(#u+es`nJxuKbE=8TStylCm@WyhnD{*-{NSY?z=DDhYXPOLsUf8UY>oU#lg;g-cb&^<<SCT$R~+`QM;Y*gZp(c%lS?=>76rrP=1`rd%-y<D_h@5rT7)zekO>~Cm<tv~1?Onu)>`j6^BIi>|IBM<1JO~0eN@<`c}RSD;WHNAlU-@P2~XIdPtn3!O%E9A%jv~iAK-~77`$HIoDNKHgS!jhN<X%PHBbUam*^rQfeSM97@vJ&{B}8UU^B<BZq}t5Gtca0s1(a5-pE@i=v<wr%t5LuHlANG{Fv6amwz~Ypf?I10p_S1;g_buaB0m#0YLBYS0k)65yHM;;??VrNLQyqlYm8Qqmoyq?(7<zhWstWSn|eaGcLrb7-0b?xHc{6oK4a$F2B(FG$C=Iaag0*Q|)*H?;5wH3L~^>^;E4K$vF}M+e6^3VtaPL7B#NehP_pmgKU&XC!*;STRw&v6%mU0a9dJk-$2fQN5w_Jugaf|VKA01!dZ2nt20RNt*=B*6rUj5a0|ekBAI;M*sRL(&%A7f(qJ#Vb!_rRnJLO0TQwi4mu|upzl>3MF|)pNc!Be!Z26A4>TjVQV|nNX2As6%eI*J|*M0$dSbG;k!Qptw*l?GqQS`B~zLM33+mDoT+$UG5+S$JI{UIH#jW7vPekYF_&<;?}A<VhEGjD7{zC;VRTU$lKv(403VWac%tK4>R_g(+W%~)n9ExaLL(m+y~VS5=ca1Gh*s$a<0Z=5%##8?FveB60`cxz5ywq0ZhPJ^VreRv&PT{BmgER8j0Fz=`_F<}NhMC>2$KR=#4qLIPg(YL3C@s^|IA6uBRH6rGlik>k0Hn4|e-Jkw4`da;5w8EW=^X50dzTtZh5M5BcJPZ}k69pLM6bu'
    b'MLgZ~k}<Xn>0trtRYQ>TFwr8h78ol@a+%at<B`r+|ZGLk-?4A@?&di!&b(DDt~GPYC4z*olQL?kxF!_cL|WwD*A1MHcgs#V=@s-uNSf%mo@_RI6gh#S(%#fw0>oV<T}+H48NUE${~J2SWm8v9^7lB?K0dl(^m?IdX;cZyKCrO$R2VPsMu<{SHuBthI3543GLGX6$Z;pj77nRTftzlSL79b%N){j`+Fl$W7PE2xQed9$u0EMeKSz93BlvuXr3?KT-zr51y|GxFL(p@VD`+C<DyS|fbrt!4n2viFI+$T!$T+%1YrLTE8e`hXUo2$j+V*YT1O-p2~7y07-zbC5A=iar!{E7>zL)e^v;goY&8xdFE+AKC-=+(YNi!uqIFxmz2#D+8{*bMj7Cy=Z3E!Me6r=|%;{T&Yioqm`8##)GAoaTlR{4#<*+h{32A205HHY@t|p2BOr*W030?mGV$_tik0yz2^E*>rOC;BqjmnXmBjS$0x-bDc!AQDTt>SP$6W52pP-hn7%hV%*M0-h+j)Wu*OrGbhdRddyw;vhp2w*09HfFS<XyI-3B+jl_@*(D5~N}o2&5c(|K^xjVMkUTgSYPnQ|0kXQlsORr`MmB1K7Y`{iAf|I?c!Wk`%AYW6vfObOa3VjE)pFRO^aT}OErM@%8IM@c}5Q7f%D0GRWNOPzA2GMVPNXcxKcx>6c7qQkm&>%H?93IeDuu7oXxfpS7fDT&=Xn2+%-?yyEG_Dm|jFURR!qiI41;(M-9{d|L1WIiXC|Jwxh1-Pf$&Weg3GuM&kR`P$0zGhw}xpT$UpP|rRk3?k3UbXLAK<kQOK<Mwaf1S0D_X>Am%|D|-Zm?_zdrPM<tgarl6}D*?1;E5f<B93+TH<jNCqz(FoBv2svAEhB0fA82`^BVlSJiog+ZLCQd~Vev1)&)#xOv!V7b#Otq(Ok{`ek9LlyUA^k9c1tf+<c@*}V9Q+z~3b!knbm?BzthB&51zVG<7-@j*S#Rj?$9DNj@T_xhH$40}$8gA+>fq6g;?1Pn#Fu!4|$vRTe2HLcK`hN7_<d$ACuG1ZJ^xFqo&QF{z^ZUoh($6#=vYrJ}5kUmTygppa5%BUl*eY~y|5qArM-WE;{5i;VohvGvrS_fonZ#!ac4Kmnt-vVv!)gN5~SnR{+@_I^vIS0+O*qkmMFY%GV*&mwTY8a0`1lzLueMqR&A#(w^=okEty$EW<f)8$0&haKEB0~f@GZSOf&~7;#<wNpkq1l=iAu0Lcfp(SM1vzbg@R{Fbi@0>#39}ZVn+9G=G19W)Zwbn^i7ANh4#}g6JZuoHOPOnp|FOVs8z6*?pap}7J%T12k86V%j#|`iXlWwEfNflpT+Fg&6(Om!c!(wYgfw8rp-!~Fm~Sr6d*Rb9>G_$JJydoJ_ZmXEn($QuISwTv!q8}PvTZ$uWmKf__1iQfP9f6eMOW4pX}%r&!7Wwqpv9O?FEaf!GOq6lrI-t6VL7ul9(g*W8U_J;{PHFLgYtf_CGkVR6P<Slf`H4KMjBf=n-Mp@;J0VCnqHv<ko7eLuD-CH-b^%|@mcMm9@m1M1*3lijq+H1xFx-~zkJ$RNG?hA$k&@wB}Q}eAav#}vvUaxQ#VH*c+k~b0n!&Z(~0x~Tw*8TMCPDARvh?k&~9Hg2c%IYM#%vf4eel632PDeO!vdLyY4(XIRdco&!o#Yay~#G(#0L`@GH*eN}mwaqTNooY$0IY;<F+Vw}o^L?+beD7DHUg_e)lrt_$PIT0j~s;DOXLR??#&uONbDi!%F+aT|WIXR)jGRnNxG8FPC5v;HFYmc_Gfckro+Kx|P?Ot^fqqb5cS>_(dbO=;+Qen%nF;&Z_*{X?BV29UOoL`zW>S?kQcHCoic^0c`EdaI%F`}9L}j^wB*AApf1P2>ocrJ1vD7_JA+ac`+ZcH|>>vJ9hi<a<s@Lp`)kGKrlIg>>JHT!kLk!nCz`&C!LZViSzP)?@h$+p9|=PSL6meFe^=vDgGPc`y1=r=An8$Qj-;U^bneGa|Po8fKx{dA+h|;3z&XQy@es7#5R0qyddf54;8Up~!I8!vM`LLw=ecO'
    b'>G;;*mT@Fupe)<B+NwDq~*Hr(_b(F-?BQ#H>s0ryRqBx>Vf7Xey3kBas=%wKHShnsq;CNKC&zwZ<Lxs^~QDlAMgXXG!i91xt{8jCO?o-xch*)6+T)Wx#qYK$%H$hn<Dj&=h9m9VyuR|A}6z8WFB(-3$*LUWZ#=#(pWwd;KX>^*MtITMxVEP!TOS<EJsbCK>6)<tvswN2G*8CMD6B-cGz2$$S@CzN#PD?S>qhn0{0PHw4aoJd<oC6BDc%z!=1$69Dsvmre;$6LZWAO@G`2)6oD{u$SVys@52Kyu}LCpRNZ2O10Xvz>YpkYk_YcK$E56t3YF;*vVL1sF@HY&V)XqDIs7ej)ixBGdsa=E!dW`mscjp+<EQYRF%}a&x+q8^YeE?Y@OpBy+JO??TOgIP2{z~T{aJa40;W~0>|U}aeLcASm!!Y(4l0l6Msr8mDN8jCSx2pNj*yZd1X=%%dT&UCPmm4)!Zu|__R;Hi<pR!x^$TS9D_{6%*1?t??snP<&ot!iQ%NQcx4Lb=&*bcXNEQHQe^&*~^zDA?;Z2EZ%;*@qqMw4!{g`I{u%H%NS`(YPiE7q(I`i_#XQha;99lYFrnyGWS^0&GoMeCPrvT%=j#SiJn>dE!ZmKY07TTzPLaD*%c|Prk#f1c@ML`C~N3LEok`ZYyBeW-dCLE&rV^fVuX8e;R?3`VaI)kUrQdt8EuEeXo+^ZU0flq@sQZLO=xG@k@Y<i;6!4lRBy1CVk4a?AmFhW&r6RR#pr1uaCAol^|5<}>R`>Ma<U?ScS0fWxkD^7$~Ou%8o#`>yH>3-^O<k#^=3w^r81PjC22wgGDt|Qh8o6019prOXA_>DhrhAiZ_f_-tl0ijf>xs7_)mK#!H4&ot)drKD85Hh1OO-)W-rOJq*&Q6c{l#-IZ8jQ@*ZMeuZ5#{(F8woJz6VY+-bOLSoLAXt{u?unbPaX52Dd(r2%lIZ*@N(HtcG;)9(>XN(Jwo6t@uoqSC*5-XXsqb|#v~H7Ye@WQtEBIbt}t(T&YC~@OPRE5;ZVY`M81y@Ln9K9qpH|s)Upa4Zl8eUF|`|j*m)rXR9uefgkFS!*WYwegQ$MEc}GG$Pkfyr-NJEbWlOq$^jR<)EfaoQ*Xd{EMzb8{^7!nGYKlPmVcHD1A6pM>UZGei@#PrJQ0)IWDlp5bRnGbyPAM}<i>jgrfijQt!;pS0sEuOiJlEtGAsTY$uh`pF5SGr`yY>$IgGDsN)wALq$6n}kdT&piNR`4DP4*`F`0arzynPMjP#hjI?2bhr>e2H>fx#JqBij`}oCC~eJ55eh&XM>(q#^^4-#jX1Z2>i_1!>U(<m#sHZ2FVSo_$vEpj6Ogsg3KRzuMi`g@+lyr_9~@@5Y*Dl#DDbSzTo_hGq}F*cW8HXF^sk$2g9&`ZN#i)gWUEAjB}E8L-rX<ebQWL2&>3x6ELjNl`jmjX>yGtE;!cRvg@K=3H2t28^lBo^f<ws^rMJ6x%JddPe$A+Uy{%H=?24N6?|)twmWd*eXb#IRk(4k^o~bK<_7d_&-d?u@yLytCigQD9*yOHNe+LHYr6yjw&+dx36!mKKpscDjQ_kU4Bq+Nub1)!24s4OM}etrzoSA^M>nMH*^&jtN%%dUQP+0QrLf7=jnE*j+%d#`AnRyYg$Qq7k*a`0t$SK=}epw255o)8a0IDJ8wR{3rRxC4^7!F&8h;Mx0N9q!+HkTt)ZASF$R8NyHM5KbgYu0sFgKAoX03jXs5?@H-gZpFQ}%SURv<7rL!0}h#$nCW-0sV8-~ZL3jMx2s*{32bUehV(K%XdR$reFv$r$jF|H1cr2PqiaVN&1ApP<>Rvgtay+r}8Fc2SmB3hpEFP;&O9~6l6{rc5x)s{}-4|rvfKQ9)ZH=)@>3xT0`+)RzwWh6@dZ0zzJe(09@?mPQ~_ul`#kGn4keG(XC!^Bp)f-a*nba`$TZSj>8Ed{U7s_<y~=kLjSCFDs{BZQ%+Kj#I3MIKr%j#d|K&Z$N73z590c*b$r<P6-iStak2s^;;*P5|5GsvB@M+h4tRZ*<n1K(Qr+8X?G4<tYykV(dj%(M4z$?u&N'
    b'3tH0@Tk0S7!u!NvVQBi@AH*u2_Wb_tfGC=6p`oQk*E!ZoGr6O>WZH|3U^JFDiV_%Omx0A|`P;M=^1Bh#iaGSGsp`NR(%%+yu*M#}BMyz*E-tOhnbHm#@V*aNb+)v3B`m#S)xX)8o;gIHBz1KS&<9ApaJI%knXJ>diOai|6*_QA7^T}_yFs2tbjABd^>I?p1w`MEaGM;QVR2#VHfp^M+UFU+n6dD(0xGgxQ%Jya<Lt0fY>ovKuux_Rkm_??;8QOl3Ey>8lfvfq%Ru%O{yKVAza{?^Z^hh&oCHb`*a17(B$=E8Ym-9KIzM=4%95+M6g~Uhq5}rya2EFc4J7M{sx~Yt+`Bz;jm^R|BVqnM)!6LsJSE|CE5i>b)90QE{{e}EpyGbNselj&%zvn{PSOw*Ih#t!5X8D&^4&GU_h}_^`LQKy^J6g}oCoSxNZllGDE^fSj#db03T(vg~=OI21X@Ow9cPQ?re8WqESqmg}28;yODF=!7rWc{E&Zmvs>%eKY3szugVjJ*#VZipn!Rz8W1-ti0u>`E_s)9~XJyiKLltqsypXh|4>8gwX&nrn@X2&U&-6ZM&lyd~ts@KA$XJOhPNlPmDwe!;eHG~QE!4U1Xvx!*scO7WPAdP-4mLtYYt(#tT1zK3I1j{*vtY{$e>)N4;4DsGH*n4sP)An4ugN1OIOB`n+g#H+cD`*+NEY%vBS!o}b_<$cY+jVcS-LZ*LhnvPM2Wi|=ACo=dOD5D?P5Q0GRi{q7|E$cT1q<*M5XwQp$)kL_Y@21h#b=ITc$2Bnn8!|W=J<AOUpykF>NCJb>UfKhpnK@#?X=4qpy5W$unQuj0(3-lyln|3cmk#FYh-!q<-T`F+|x)F|6sP0sP?JHXD2-)J)m*%YPnX!wuM8a79TG21i@R%p;;;NYGcS--t-AR=sDkmA92gG<s{RH<l(9Eq4MVcm2}~>Ez51ZfrGfTF;b0=eS~&9&y<mv(g%5<0j8Dd;{S}N)!6fwJftl8Q#d!RwfjUH@I9rVrSs@sKHJq5s>RTU;WtsJ@`t9{4@R!!6y$5Lnyo4Y>cThLOkTrxIj4Cw+dBp>B)$6j=7hx18uFV>V}RJFY;Ns1&na3H*|P6#cNwpXRQ~hGyFK5;2)_N1``*lyy|3DB32kfqvB7JY3Mjf1iK7>{<A)8G?KaROzS<?g(HE47Z=qq(_OvqGt1KhbhHj%~3=8B%4f6z{SQ?=onpgr2=ZG#IiRx-thp_m<x7Q$JT$j7pJ>TL7@i*tkVkLCyon8Ijp4`rFA!AaPROa*VX=2jEm;tA;?Ezd`!$#>XC~m8r&XgCVyxQ_q=ZhbrWMc-nm+8UicV#2H)~akoL<f?nZ-(q$HHFX=aG^_*)(uLO3^cbNs@dvP2A<-U;x2a*{9No#;mL)Y&mURg@4mkn&SSNU;wIDmDT%|?3#lb?YS}bG^TwiW8VmpR>rB&df6&amp;gop=#1N#LtKEka!f+=Z5#)M*aetGfuq2prT=0^#g>!)rZU#PeY8LM6rbmwZ;P91dQ|%R?(8I6c`f-egVafpio9aa0=8Dm2p6{^+6mTpD+K=CQBd&L8ck0o=PdtU3jVN4FmA0W+5UCGmY~1EFZMUe1lSbC^a5YE#=ye~Pq9sThq{ZDOnCQ3HTNGF6SLjZWXu{<`hsp6;jn+gTv}=ESi_fFGbM{IyS|L3RDD)S;bwsdYKKrt9WX^WjA_^qP$&;W0n=4(kEt;_Y`!W!0iW2tGI{1sHv3eUG$>@Oy!5_Gvxb5K%w@o`!?-?fwb8wv(qObJzSfP1n2`Y9w!kb`XXkaatM;H8_wum=lBkC&>u$QlFh7|eiFrI_r%@~9k1CJ+jMKR`*%Bf)4sMc%pD20s*h$m9m|lW}?qFZLEk>a#p`<ugD^iUU3{jK^(vH-qd!E8>MQ@^axL4-<5g$QQc;P7XV*Rg3t=F7v535j%YyS5;9{C0I`Pux)2~b8JFLSI=R2wr}6a{G(^4(m0B=gDb5*F=Ohauu?+;G(5w=?XIj?-k51o5J9I)B98@4`T41}jKXpA~HcG{<D!&VwwERdA8bvx)WoCBqla?x0Qd)R'
    b'SZ^q>3F5p()7#Z+1w+^BMT!cFzLUCG#H$^VfDHOs4s)nM}^*MZMUmNM}{*&Xa9S18?{u6SUbT&o)7eU1jJ5zD#)1E{3RVh%yKUB#&-MF?$SS40wqCF^s!9IZYBuW`_rp@e|<UO>J(vRTPXz!)TZog&_6_G`=DD^AD%A)0P@KUK<ig@`udQ-xnVlJ68~6*BKm6(@_y>)Qy6peQ}G+j5U|I%p)X#n5}Za9ZH6_OrkR226&V34o$A8w!2(Zd4XsA5P;%k$-x1grqg%8KD){8Iz2?McSFimvRNEYjSly@jvwH=lAn|H@Q0n@Y%c(pB_||12Is!V`j|YHWKZ(0M=Ej}Xxfz4AVL>FMIfBfr=TT7Lw1X%!*cvTEfD!rfy_3|m}4D&LGdq9aGRTO;L-WS!@p@)?<qgGxS#?+n35prrfg`%aCu-P*xxQ}I4l4Y1z=?}f3CHSv7hvL_4f8)QbAIl07cibonU^){y1t@uAW!n@iJY9neg9)KV3ZtM1@O%-r?Dpmi(8@HVMKaz(<s$N(hOp4E92Mb6wX~t_+?A(5zd;4`aezA6s^C_QYA)>;yFZrx2MUOE_B3oGq`2czyx1v7(D{u>~a7{Owm;iD%7|vp+6J;0xecVgj_w!;gqYm2=~dBoqpY)!XI93Ba8&Xa5BaPz<M+jVn)&ghR$RJNqTp`*Z7BDWU&6KP6IGHrz969<G5YIhL2ERdqZt*s}pU)#70Rr;6MogT%<W3H10&p;-s5O}nA}5Z)^OqzvImXgBr$4XgDm2;%O8%m|NA-+=8YOWjRjoer&2@qPb}nqVdx0oii8<b|YR$UYNEj$TX~6qd~}K)1Cv+=88h-aRWc_OFSpl7+~?0)3a@<h#AmCs~`<Xv$QIaP~nTqV;}-hrTQeLMF6^)?b~X7?Ysp3awZr0IwV3yv>lVd^e1`btOG+wO>s#*Vn*?66(BEZKe$NyK>p0J8=qy>4?FP3cz)$RUqgoV3whPK{$UgRP7HJlzz8hH{WzE-RX{uKzHJO#j@s&{V(;ti+3~fBx^#7gRGpm`t}TLPEBfR{9^^n8H2liLhKX^V9{XYz%0ghaQ3>9v|a>ZgJv@R!&t~vS}h$6eZKt$(y)<CD~%9s_Wo4ZUsi8Tc>td`@p6pcC#ys4gw5jCebjc~1?gX&;*@^!S3S7KuKq8Zya~}KZMpRUmPb>~Hkc?wJsIUmp25}n*zE4#mmdtNj4W|nU(c}39UTD8aseA_r@6F1_ZGBN7s=nET$+J#VLW9M1i{h58t+21KIPbH^D>Py>{%oBiuHtnc4@M?0r@NuLZcbZdzzMa57%gxSBOW_!1bZv4iD<NLW^E*Fb|<htWm;D5tQ(BavmR_SQ-#Cnw0e8e4OaDg`N|Ae+AI=Sd{9hF;b|sB7m-RZipUDRlU-PFF9vXn3s)fv#d{Q+x^!OZe*!Y@2MQ-&%Q)%F+Zj!4pI+dlo;xAH55Koal_p?O#|ejW2D*+85Xj6(SI&VhZn#~%_r`R)c`uf)JXW~IrxHmhzlVevpZR(1hnaZ=$JL!>@Eh2W;6Xfc*gIIIB(4OP6oRI5m?HW0*bhR>MpEFvCm#r^@FD)u7t)m(uYmi0+c3?4~X1=BcaN2uF?_>phRE;pypW7dT^)yQWw{nkoF|7v?H$emMK+A*VEi#2A4jvJoDAR)YXy$wXx;^TlMrUtA5t`<#|m{UF%f46vOgJr-R+BTs9UzHZ_^huY$KTC(xoUsycP^Z96-n2-DT}RW8^}lpm;9r;Z#^(7G+PT7(QBCLu`c*emCRr8<oa8X(Le1)ud?`W}8-pB2SH64#)FLsokBu`Kpa<W~9C%HTFs0*bzL3#+q2R3i|8ykN7#uyZf=3?$Rp5a+@HSH?_Ep3{T8F}*;*y%m++zw6_w_qUw#Hr&#S*DZ1Pn39UUda2?52SJrn!kOq6yqwOCpw^{Omu=zs7$z0RO{1)bb#?mI38fOAr85p^Fw~q#Xf)D<aa*uuVZ*8@J@~2Aeg3U^^6Ir@BWFR~#E;tMvz5Uwb@%?%26-0&AohS=o+J&jRz7uKv5|iB$9?qr=S&%oU?x5~PF%i?DK0ZOlyb$@'
    b'oSCY`iZCY$|1F2>;vD<iwFf5g4jJ~EfV39dgC_@#i|?h*eR&@jTIfnM4%C%y8f^qyWO9)aA>W;|R9`{xx+|j=*8+O6L!{sLxfA1hg*bLEhCv7e&D56oO!|dkxIVctWzTIq*+~*r<E4q83>4nm5dQbc-h|xW+yOv?;4R+~(^Jhv_|qe07>!HCv;jH$52$TO*g5`liEwS;@Oeev`$Nrj3+pf}8+90*4#CiE>DR^i9_=}8Y+&4?HiKeL(<8MYw6Ly<7`kW8kRhuTHjaI)sLR$Net4d}6RHVGmgRO3P+Kf|t!6~Mawf;m-w5GSSkZ9FIP_DhZU1d-4dSHJ%BP9)LF4q3Fq0K0<`@5~-f+-!)ksV;G0A0g$JoSD<=s5dF+_aO%eIYLFPF$U-T;v~1#fR_LG}-ILdgqO>YBu~XjwXX$Y7~V%Nrbu7?@YJd8^*8p}C8@i%~k)V>x0mv{DWp6g4e*>c&2|I#LLSt;WNh|GQ_ho`Lr1k6az{zJOoHz&`^j<T=k~I<mA8ZJPAAoVh#xf%0}?mcVy0kQDR~m7v^As~Mj&UDh;0g-xemThRna1s7tt=NpI~A7H^WI9q>TNip(^9I!FjEBoaAR{OYpni?q2b$6L`Td2_vyExnB>U~>{)PlpoQ$xT8Nt9VSq9S!k>0nWWr#9Rcb<WRnWuQ&^+CIHD7UIoaonV<k&9#uyjwn93`T!g};9k)B4CC;iUVw&^>we|tFLGqPBf}?5!#!Q+VzfKApAdaBsa7fGi(TKdfFDXfs1H^=rl<Q2kk>3zVPm4aH&VDUHZTpJJL)O=v%)MXfd?jHhL<+q=2npgrRy{OdciJ;9hJrU>vj}}&m^_wzAO_Xy}p)Arn*oPk7lLX7q$-Je+mvsn)-?#x|nfKG&gIoe(HY1AG^6h7?6Oini}0O_#?wcTEqbSBhN>GG_nzy+nwUbkO{F4J0y~y1u_Li!S~ld`8=OW%RGHdDbSeAKg0j@wma;5Jzy(c2VJqhTYr{8Gf735u<6_RuqK5a_^PG-rsD?sV;Uoj`%iJ8Q#-c0POr#n3TsHsFUG;=aB_|a468Cy8rcw7#bgj?JSHD!k)dGI1*K?P*#`FxaeJ6^Gm5;aWOI@`P~gPo$(`&j)L}W5cZ#V}g|2jHd*XN#)M7_@u&VQ;U2HcY!Bj-fO&8Q#$b=9M!s2PL0J+1OHng7@Q{ADY`Yu_VIk2r>1Ic;hH<0zw>8;KC1C0jg_oG+TC1B3ojRz2rg9w#P+aCSchp`IIGT`vhHWB*mu8abhPB{U|nZg**@JJ9FZ*-9Q4^D|v;MSb_;{}&m(PCN|0`AF5o11N;HQ9@#ui#eT1G5Q{iPkF@1hH8S!CX@HxgqIm|J%IB^nLp*{w0>xfAm|oWm?gnTxd`Wl+|-S^n+eKpajh?V`7X)JOLx8u_l&!iIp`j0?aMNWHn@~D}5hnTp$#wOL)VMpmPu4y#nxlfPqilB}cJ4)KS3AoyJ%ANDbC~A;Zpw+ZB3T+Ji*+GVLVd#6}+F5o|Uu7)wW(>}#Y`$gVlAhI-^HMB4h|UA0l<$E}ng$5lRn)HMrt!<J?IDmI96ftl&0wAV#13Y0=<OAUmxzT3IGaS3=E99xP3jck#3Z6KNr*WO|@?fuPjdunnb8}1BjwrihJrxW(~fkt#vKSgjW1N?oM=UC>?@{5Y*(=5W1&FzpTakj_+@z9obfwz<49aML1U2ad9=|1HoMN|HPP5)R#Y~?*z71VqB_|rQ;W_!}Aj){SmrNaM)@E|$}`hLpJoxLoLEz52SUA?WvyqC3FZ`~oDh@=D(pcZoEPC&a0K>F^{07Rc)2rDmrrTp%S^SalyQ94M~yaH|436I!*ur<PMUaHIHos*B+bbc*szhCrH3h<WwYAN@DzZX`I#|JjgVlrcroz+G>Wk2J)t2%M$zbJW#h$mvmy%UrOx^p-5#ud&q8m^vi*n;kz*j5dPATKm#D-Op-TENlY7P>FCEPc+pSQod1<45!Fxv!1z7j{-|QOi%qg@5PcsMf-o!rYXH3uM)esj2SCU}>`Jd2x%my@I#_Z4^;J<}@%1OvQF7Lq1L(vU<I@_s#Ureg*'
    b'3!lcNdLA!M`3;KyU;0vD%gf4&(UQSSYQ;`R>YG-w8b%;~zf&jFxd@b^yC84zlLUNvhv=Q-29Z>`#>2iFwH{n}-l4brDqR!*pE+X^cKWsW5}xY0=ZDUUr&UGfdVaR0HQavqWy67v3&LcT>#x=Xl<L?!HzE{PKE%B)`Ind|s;T{y9DOM}sh{RzIjs_`V?;Mz?dC*jwO`<#zYCJ3R>kQjxhrW{+F-!El5D-&~-4;xfWG2{X32V5b*B(6x_)HtNh9?5Zh55+}npzB`X{+7YVV}<uL7&-H9wP5yYC3=?7&NU{$H6Xr>=im{r;0q2;`?!M{o?M`OU#{o$rL-X%KyKzOZC#5#@fheAdmy(b3o!>9x+J4Ba>T^n-+b8@%x!Fo{_Zur$c^IAD~$)-mL9nM-As@R-o$xY*|-vtFjWp`J08QbIBLtxc7nUS>Kmy#v)yViTn~md=Gxp<7r1vjXzEh3bmYo4G;qTV;CS+k(t)&Gga~*h42w)#Vb7n%FJFYzTOj19S3h^Fx(m&i$7Xrvqntgjej#B=Wmy}Kk@(5lKDEVcWsef0QR6+RHZuy<@aK-kfP^cCEA5wvFf(9WB?(LOd@;B+26b@wTs*gtU`#n!g*o-2e6!mn$8^l-53^oRMYomjvyT)>mP&KHDl+OQM0EY>5}<En9IqL5)7WnUV)Fv4Iy?4n7tSm<i%zY$23ZeBt;g$Lx`9}y<wg3Bc6)&S&CgvOZm9Xlwjdcb*XHp4lGW9MmE->>6#us~C$gYK6sjz(L}&N1fc@E$nD^2@OP#lvLP37|+I@pAY0R~NI!*G@WqITr;5a>)o+_J7W!{?Pw&2$f9LE9#GgrFx%ZaZF|Exj61m7aRmX8)1;g+E|&Xj4@1fF!eoyg-eQe<;hu9mGL(Hdj|7a*HKHJhlJoK8|Z*g~2ft=>#=dee;RGjh-k1isN*s8QF6-gDamKT^B_n?FF&2{NXR5D$;jOo#n;<IXoP(AJ1dqE0N_6_zdUuk!==RTG^ej*)G*$pw6@kV@|%R-sD3c4WtdlrEfg9>JU|E&`_3_mc>_3eDdA^}0EUKAplJ1<7Lu)W}goH1Q?a&p$6RBmGSV4w|~)&=LKcI#O8*L#wzg%uXa=RK-GX`*-vSV`Io(z-hif{$P+>nmSoJ#`LX-!ue&~h4GibPK~^R0mYbxMegAnt3f-jMW~x011w~jL#QsB(zq!3>s;lGV=bF!l<RBT7K`i778DTb?4>>+*(yCUJWeXaTkRFS_On7z&v;810K(4mdrio$Arp5utd=BY*Fa7t)cz`_S&rupwy!vN(a0C#%5rSIrebUM^H@!tCo;CCtmY7+@Wpaoz7S}bosxV)B}b|Tgn8?>(^n<9v-XrxCKVa{$hs@D7xb=1ioskg2<HvZ#BC>71(D%B?swxl+e<;JcQG?8SbxAWI!_3F59aYOh0&>mCBq=f(nP-8h@J=4*wrv<Lw9=9VSw}DjN){ah#c|MvUDcfWu_I|Ml-gTXFUqIP+5Mo7!lYd4C76<Qg9Jukx?WGYnhIBP531Wn-2wq!*(l+?5m8{fI7Er5pimNbhFPNanu<Yl^4^*6)ZnaN_l*7kMrN%Kl5O*+Az}`L&IGVlN4u+|GD-kcMJtL9jDvip|6--6mSMUm;I;rw@<9?!SIGY@-EA8>I<yj7W|gq>^BInQ*C;(%i`POP6x<@MGIa*(L7|mf4O?mr~A@GeXYv->9&;;UFzzT4q;1TN09v}Lk2Qx<DXo6kLnPC^4@tLG)+<#osPG=UjpoQaZ23xluJj(k@UR(+^*5Uk2%J-eUhwTrq@%u=a&2urTQQaF0E^AUCKVDZ3g4j({x!dsm5E|Tj*$_#%|vGO0X9#%(B4FN6x$)Z5-*4ie3xyv&-U*+;oam?^80sxHX7Ez4$9@9KN7H50aTr>jrw>%y+uUO|-^)#%90QXP{|-p4U&yI1^&71^y@60d^Ak*bZoE9o0E-#<{3?(f;_BCl&ib#?VF6gZLw0GHB5tD9a7591l|UBpv}4ND>Off<6;Al5@gXmBrsuCWGzt32J{kt0MDknl3;IX3WpRI+&ZK0F=|+CUB?7AHjb`v'
    b'2f@7Ab6v_oF#Os+o2S~y99b**93lTpCcM8B0?pGnU`g&+>!6Zuz9!;jOI`iVHf<oi;^mZwe~19Fr}X5a=pVR&8D_ezYkq6CYX#HHZRRISBT(JtFg6sFIAMBcqZ#I8N3L)?q}QbC%>Y48Fx=l?i=c!9{KOPM)3i2YpUlUX_IAmNjv1h4i}^eJPy#iU=P(K$A_{*pX0t|^!QDpa|;4V>|D^bOF5pzH#XvVjazS<bk9y47Bt#s&BSNEa#JAWz8Ri;w@IT+I?*p1gjZFwybVS8@H2Pr`?CvrmMU4E@kpRn@+^xKJ<vPIT9A7G!^YNSu|2bZMkaj#e{A=XU9+I%-B@g6Bt*WQJSAa7fO9$!x%zpJd?F>i96;Og<`OxQRmKiJcGnR#+y9(m1HEYItiIZqM~ga4`hM+hwOz5rgJc1JTIR)K`<(`l0C%jq6kCLnR-ys!Fw|iXTijx7qIwL6U}VcxTyu`iyv=bhcL5N&Umu_Qu`Safu5faMq9MV&6O1U&nBZJj?@amXKBbQlQ<5Ij%l#X5Df^Mox4y;62^f$2huqIFYk1230)BsJjP!?bC?x+L0`;ru!#-}NgLZS^v{A7eF4N{RrW^d{K>mCd0h+mg5}-x-W%~k39SPQGHU-3xzn*;`%$h(cGcq#CQGA2dRQD=tn)YLXu2I*?{T}XcpFb(d@daTPCZYs?ClksxI1ycuGwAo3D;e66CAje;VwZRJ7X^UDCSS_E#?0c0dn33|Jg@{ZS2__Zr+W(B<SL4?Za^IWnk0CJr!&%mx`I%jHC*XXsJ3r8^(U5u1<;oq9=-S`#A5qm+<n+k{tS+U3vB-;rPJ<XCwZ?&<-Ht>Mn<M&TiJbV*@55m#-1XzCA)DC3yVI&aSOx3HTv0kPG85)Y1iAney&!*dj&e@`0w?Iz>Kd#4lLN3Sk+JS4je=+fgomLV|_Z@#BQ+thg9{6Dyh##9dgARFj#hD#h6{Vep((cy>I#YS@wv=n7x_!p$8eH{~iH!X$;ckBvu|C8cFiXz~>6aa504$P2UI$^}jx72n^X~F6fVO1Uoh0OWp~sNDr^Jaeh+3d9)s}<IhZxw54tAd&odY&Z@sS(gUA0-P5-76ZNjJ^XVb$s##F)hQYjOb{L&e4NrdGq!6rV`Ed%uMk=5;GVUWq$)IaoD?#G;J5;1~?Op0bWevWFA+NInxm><-kdM~*d-V-9ON^NTQWpYD6-Gm*G^CZ=BwIR=ygY&~u#N^mWlrIoIIa*_99UhHEnr58CC71>thz}95q?J~SgYT<sbfqtLW0ddG+j{>1LM@G8RuD57GsjDn?q#MHl6oN*i%4peEw8uz&UDE5<b)DUVTkvYME4jpM79O+SMZbt0FK0ppjmcgN7(>bFDQ5aGjl5o$!egH13cr;(RkvM0S;d1#Njnl^kvEy~^j{%;1lq)@6OOt%i4bN5sc+b`5cx1UUIpJdyzM9_vSp`U4P-|0A!ca15}x9Tr!*yw9^Rp~_QHZ`8qy0K31O<rz$0bw%&L`LOq*&vHnGBxV=K^Q~nSn7OZL)-@(!F=6TILIVM~x>c(nDH^na$)nR2IcI%tb?Pb4^E=1aVvmTNqt*6U&@2p6jkjA7#St|9kYtc{KT5P)$^h1Nqd;qv?Q!e`NWjjZ!F||z6mJxh)xnvWveL=tSiOQ&>gU+U4g>Y8ZKBH74xb}jVUkzNa$m7~qOsGH7KWX;59&qNrIA3(Pa>~r6}-Qkk8zfpJ@>eJ>`11<uNmjway%e%0Z#Gq1-2R*+(XjiKTKzH#TRY+k<UaX?BFG<BG8}v(MH$3uj?QwQ!Di^-rH`NLfqX)rbHla>7=M3aCZYp<LFJ9=PtJ<%2OE7S`O#;+t(+)%!+{cqCrw@dDA_{%(dWR^8Qu%FmQHfkE8Um039zBZ~X&T<v}28KUp44BB_I=Zg|4L$>DyLR0uDqeglBB-~f-Cm;Jsb8b5{-WgVUlc~VOV!mML@!ADYu+apP0JJQ*cB`voPxgLkk#y^z{IfKuK;le-gu^qWJo|n9IxxjTVSe5EX*A?0YyxTPuT!c}|h9^lqY|p#z+e#@h!c~*Q)Zh|C+=`&}jYzd'
    b'`uPTG@H9#t_dt|@f?J#&;f7gT!;Vb`{#yR*|ns6!2gPKza6J@^66He>Y!*?yh(#a9TJjzDY?%iQ>+1~Fe(~HnfvPdDUGA02LzPTbS{1Kn?@ad@%z=+5=G<~M*rGf=Xk8V9gV_Cx67*;MPb8`rUal$~-fmC1h{sq5rg9m_opnF$4x(;3HU?I#A)bBUT#=_G(W|}kR%Rukwcj8hVD~gIy_%9=|BPiu|o!6gg<Jjh~7+60@V4)~?mz7}bQ@1hky~WM0{X>J_>fJPU%WARA;~ZY}MpcivqGgLKR!(i^*p#BUp{IPLC!_tRek8(*xiy}e>_fhNN;%;w;kk96NT?(pn_Aaus;$XjUI+QLLc8#B)<F>?03-vSI+jN1*_EUyH#1v57JUe2b7WH$8l+~R><s|8r>d?S2D<E(o`2vgqz19RSP*DT$tl}Vu8*cu-<z<vq3=Lc2{yZ+mkkJQv64cT{pp>d^j{64mIeARPz7JeY&UVf!HoARfFQ;Bo#D@8bPARP<QpLBxuL~J>r03r!aD<%T2DgHjz1hq(xsBMnIZ-Ts?YLeVik59M+N~*DsX**NvUr4y)p~>a)T*XLGkzo(aEkI*R@*RjT-=lX~-gotyUmaJ)1h7RiS@5`Pc#KA)aakOTd^CM4;Vs+R%smDGnOJ9&t6pq?MlfcQ@^{J`n>leX=`9@ElsamVw$^aY<JoSediR%U^uht?02CoCy8I6#}&gq&tk;^|;-_U?W&)JWmRyQ!JEjBvakMCg1^fAr!XJiCn_xGwz-=RifirIua88t0DIbvM{=_N5vZ9onFmi=lEq`K9q;2k2Ns4(bd98@v*7XuDcwwg{`|rf@`TIB7ucN(uzmx?wayR|9P2F$1am3d^5~~nTpGBS~>3sIYj0lVTXmZ9$9qm*9%+k+3raHRw}ob>fw`jEXo+Dg1BYLtxj=f;|mn!h2M>7^Z>LVKTf(N=LFif)nvwQ4jJ@M^=$pC%#I<hNBo`%RJoXaMv~{pI-UFl*={#u8~-{Vj2za1jcxeXMvoWLq8mD>@%ZqzpF-Es52y#?soK)P-5!%ps{^x;yS6E_=70{ZaP*p;?w`R&9k&h|?0R^HDWL=CSQ${lSXnx`obO5@%nW4S>BXK~q6TX>z~1q6jf~7984ebtOGG(n9a%v4AB?3HvoKYW16I=f@pu^Xs?7ZK#3io;dL#7YREJlZ<VL`3BoPS4iNjxqtk-vIc?&bCLJU%%<tsI*1GqHMHEfvAM8f#0)8rXa5f6uC%iNX6M@u*gF{$NL@Fg|`;E?-MSXkAL+h{n1ZAmotvcKC;+Weo8YJufYC~J~0bLK^JxqB!`a1LvQPc@KQLs+)KfEOk~Lh|qzC#_orn1nYPcpr!`yS1#|&T*Y4=cF0nL#x8GeSe@OV5vNmD;4({r@8_Anv!S@KC3$b2Ije&`J;$k!<vcz#4E?@vM~dHJ+Rjrkn_0M0b&d0{bEGo@xybyMq_TypR;g}-tNqAvYAg$XJlz#V&{v|npJ0sJPd^CTiF0*g_6zgL<bVuaNWCA0oEF=@!hOQLq_XQTZBtvpOR1ITa#-a-~mVBW6a+FV832S$#^ZZvn^civiH?q{X20`*te3#Or}YqGres(U7Xv)SZ@A1gfvMpwEzQ`^V$yzx#0<5uA34%uc|Ft3aLVn$3`G`G<VxS@$)N<D+Mkm?y1F}BQ-|_f+=2ih7jMjI(Gt;W%}^aIXBCfN7(&eJYXrRFUgH`o=FKif%wV`=v7f(2Ken(rS*RvLqyg>U@WXK(kMO@tH_>FyAuXV5N(#V!_li~iN@Uli>{)|Bf4w0a5MWnRM!Ef+&W~k1=@<PZt9dAOiI~q_#*2Pk{~p}yiEd-LW7u`Hq!9m70M%`bR!K^6pJ<{#GGTMHTp%;OUBb-m{56bhG39k#4{BMpjtCfhDeKSyJe#nuzrw5^U;&$Tsv|&ADYeTj*6mt03fGx4){0{o<q;1LghwgMUd7GV{+f|h42^>z8!cY-`45Ohe(>^!w?Q_#W;cyYW(J^h{23j@y=qVIU*tVZ4(s-q{JhuQP{*Yx7OyO5$msxOd)>PXuqK4s^=@b$YPs4a2'
    b'IOKFt$bzya<^vWA$Mi%JtXKWF#?h`(cfTX6VotXOkuBhvBSFyAgIHH8Q%U7}ZrrV|(z)5xv~6#wOIGtf++FJzhY)B>tlkD8g#{Vw?%Tq?xx^$%0$f)Z}B+RF2ydsUw)Y7Jzf6-lD9pu6GVFomek(eg=)&V#e_63Xs@7C@^qoBfz^_p-k+orbqSsT7=lUXQb^L@7t_VoI3rFCrHAX)l5dVI1C@)Y7>ZSzWB>AyKgAC=uUFzE?SGr{wetnRz2Swhl(SL(^+0G);GMX<3q!c?6cb({p~Jb;D7Ijk)nPYkS;vQFBoMp4|lR&+IrqdTFc6bBudjQ=q7f*07%W4HjjI+gjY}g4QwbUU^y3n=hDrn>@}UhP+KP|6tK>P7jXS`Dy@uR07!p>LF}fMHc7j^1<dXbN;DdlV@Dk5clO@zWAoSXDXn>X(!d_pc;sjuzFu9kKbKcy7@cAdFB}Z|mOJ$&xLW#bP>4VF(IOlq`Mco?QGTF}*SyO&L=WDyA87f=#TXLwZI`<(z;byg0@R@$^JF2hqHbG80Ipj<i_Y%?$`^C2&CcbBc7=3hT_D@>M1Z(6iGS0~sCiPI!mb_CSihk+rdhT}(k6DsPyxvajyB#G!NbEwS30^tvxQ!sl2p(dH;@V4>|GXsntf|WC>t6qL-4Edtx<Z@J95NEp=_GL?p_#{{dC@%l0p03=H%)`)M9?b_6heE<G2@LhQT!n^Lp8xmvEsDV#?YH7awe=N;Z&`X-SAO#>qE#eJSw<@Bw}F23=uGiW(&;WD+o}yTF}^`xCH<O4f%n=D7r15ESMZVn~qKzNEf+2s^m66nM3=L@?G8T%REhlV*--U!Z@b3^@1?;)-=?r^kGA%`MF0pz6!S*T9a@4nQrL%EISx74ik#R}9qFk7ev4AyQ<m%aPg!L*sFJW`BjM)5Wp*M=n-&snzFdpXir0<JzUzHL5<Pj;E-{eAg1n4!!|pMb9z^18m3Z!Y7{w+HM?=+aPmHW*evrmoC5c#$K;A@oZT1@+MDfN4yC(+ISet&&7cEi})?jrnp};N=yg*FTOMu$)GqRWe9EeSV&s!2&IV52UrZi;>)aVBy?P>AVcl;tjtJ~o?=thw;I8_+1Ck>S1r=9Fl+!GG`V@Ay~v_$K<F=ce{1;yD|S$1W;5Q!Hq>ePf3);HaX3G^Ltn&PL<w*}HtN>>Y|Hv+B(;60_V~=F3`una3{<OZr{p{}nK(?XH;hfi5JOEq_Nhe@y4ZPA7SbS&d&FI~G(J~hk9ffO6O3OCFc;4R4m6jPT|laU?kSiL6t^HbIhE7N1x!tsN@rB7q*jA$_q_y&fwH2){V@;8W3jb+iUJoZ-Q5fUEaks*l;#^^v{NHN1y7rW7}g@KG8pKgx2iEFbY*juPcf05Jr{9wIrZ6G^R+K6W(2hb60|TM;Fa?Z2fYH%&&sq>a-tGhxmloZpi>zdr>_dDUl{Qio(__0FBCixy5Z{TFJnprL6U?mFqFOq;(gInPm*4BxrXyID!eVve$py95S=5K<;M&B%c_kV2(Ss%GTMf~oVU1f$futsc_&g-bfbC3>gnVAYg(K3a|12s_{c}C#J@T4bnS4Gv8k4&g0(ZA>A>9D`!Cs9syQhw-wg9)TjJXXTEkVx+FMR3cO|wBz-{D#31rO4Oce~tdS6I+qZ0Xb2#Tb_#?|hE;{YEM$f62~T=AkiUFD%0qU05$$vQ8AIF+B(Yk*2!m-WZs=F^>8cVdXJbmc$f39ymYw$J`x!=DdGHawT&eBT>fd_AkD45gkZcvYRSv92;ydW8M~tW#^z)m9jaBi%t1Fx1x#S}WiIQ(d}RiY`FWc{hN^kM?+2GgA6y&(O)8+3Lymms|H^ggU7waG$?~;L<64(A;_|pRQim<gAt*nxW-6)w{U&2K8%0$p12XDKUz80AVMIy_-bMsp?t-QOjZK6*gWpA4KtAPyUF|FC&r^n#kGfZ;7GZ8Q|DSCHOLK3Rpuxy8`hE)BV<R1$=-%C{y?W1vRpKKrwkt0&~7S$n+4~3yC`XEuK=;Eo*cEw*c@~dEz=<GBhV(=Nr8^w7Acb@xC_$>Byw5PLh_qxD3`SfHGzZ'
    b'IWSpL5-00AxQ1f)bAf9%fO{%<8(Hqsl$fwb3Nbk)sz!KiT&irQCSK!V&qoTS)9(I(T~qVTj0h*QGxj_;nJGv=so0??v<b+^f!pk@u#H@W1Z<^f0smt5ng~d>uWg?rn;z?gTtBLgn-{~#nI_EJC>V(4ky?aHz!1~g=m2tG)z2mETf<felU<d?jkKWW0uPPu!I$OwpEKwXH4KP7Ha_M=`&$0Z;=Wq8kQL5#51$zVgO`t_X$j<tu4eq7u&qMoDQSa3(1=lgGbwxT9ROAyCAS8B>WQvaj%MEq2d&+{OyP(Xp*r$;#88I;9jePtv5kMG8JQWo&rDZQr-1^`gZzmr0>I--#Gc*rcR&l`(urZuY{-J~dF5@Tl1PFs9;(S3&Q#@#6>PQZi?N!4Ni>rBHp|W*22hwcIvnP~48Y&NwuZC++^=Z52V_q3`yPiq*??FJ&q~HBk0OAEN~9W007N9|O(^*Sr7agOn9QWt4_PiL2*Afl#J*ypzFUL-=PeDeJtNo7(wp=U<5KHox>iKnmE<0;Qca^n{DzWOwwV-o2P*H%LxFocA~})qDdQzfE6oN|tPuTvvv4-;lpo~$QXU}<HlcTc?G+pQRMkBw7L|oF00^>P$QL)7oY@S)T_Bt=^gFN82Qq}etEbl>9AU=ebKxsDdV6k>^XQ&Pg<Qsi1DC7;PS6m&Mx|!Q&(lHkbM3{ZGSK^VFZyGfV~HO!zAsU<iV2;3@w<6SyAk&6l-p{=AQmC`I@2OxmX5BMNz9GLk{doM#3<nVhTecZzO>@Av|BzOaZP_qBcUwx+PN088#3c+PBXr>20QpS&Qh<RDnzetl`$09VOSWp|3dH1hPN%XoP+*!Mk+X^7Ljrp{$=C5J#1}OIAT%l<p?`Yt&6601iXm3tuw#CMJ=As*y?k;|2Sk&uW~;}wsd^!|8lprm7q8R?8#Ai&$`N*qsIm7MHI;nH7U)xWB~JW9R<XMh4*9T*>Qs--pLjMt`b6=qX2RntGG!_!K|m+@T6?!8J+_+*GHlwrt?w0<lhd`5rV=`^0nLK1mx;$#r!I)NFLtgsa~+2^w8FX!?7t`aYIf&vh{IT8r>VOyop}?G&nr=4k5(cU$ad%we?Cx(4Ds6gvlq|T(4m{PMww4_heaYy<2LQ!R#nUvW>JS)Lw5{+V{Gs$ccDncsGA#A24sP^_1}v_+Q)vB=|{TOjx%^5nC<}n!pmwpPO($m}BMDDHK75lgjAn%_<oIaBjomGy2>qeWI;~$iGc^*lwu1ld!C+SV*UnpMmZIkz_HFg3VlkAwHtVndZT{r@bB_mA&Dyk3Qvq(&!w7hN>QcU@Wi`^>%S6{~GI)&Dr`=C9z64t_^a<Nj{-XiDJD#rGFLATN9hxl<xYQ%8XMGc>H{^j|}p^`rs1GRU)6W(v9Bm5o~d8xsG98jS<|plS1sximtBpoy5Fq?2q`0vkd#vjfyMJ*rGc*>yC4wrnzc{$$T)87IA5I;})z1{0svSWA2bD=DjDZD3tZ!Kg%bEg@pTNdxaJ1T*MM)^$yFZbjC{<z?h-lgmz?l^DkFOf*jxrZu57bvKu-F??Ah~$LmTB|Ijgw)VwHNynqO4-GNC`aKF`ZP4@Erqd{<E71g>n_78$sx%Tr9d_1yKjM?lf0;zk*+F}R1_Jh;9&!%X8%(8Ly=AgAVcr|ft8>Wp_ur||KsXoU83Zm~2(2ZpN#mu1NG{G?^{H-Ta6uuGwg8LK}^$Hn7@x{rj?H}EY4%&j_+S*4e9|G@R6T~XjP!5!*s(fZ6|B^f?w7Hd1&OBn!w49GmPmCCk_VE-I9+-9G(HVPJ{P^&Gb~_Bw(ynGkMk5(T{{6u9rot`luaeQ(Eo2l5-SXM!oo9W!V}un6g7O>)C;CU%%2rZX!hrfCL^4}erlAY6JtAM(q?r%r1i<07d<WxNi?$lK{J$Pl{4`iUE8^;(P_WT(6L7a+0$!MCq&lT{)c%cp>ipIrs+PJ$YMCI_Y}FcOKMvoRlV_)3YFtOWl1q{pbe*?7`p32ZEyQo+p*mGG?O7t>`0wBS^uncOkgsdEfb6{+;!W|Me&@b3PT{>PXXa%gzo;`ao@vLAH<s'
    b'@F`v?TR)#rf<Tj@4`N#xXKUkCluBfj0EY6uMyY3Kb**fQ9cRk}rEZph}C<wd0bx0lu^8%Q+@C6041Y(tgwg#w23tq&OSnlOZS+xFvo*tfZ`XZjL%eNMG}&j`0D5kIe$F)iO=EYd{;=xD)Fl&XBe`*9w=1T6^@WCH6BB8s_bv?!OeAydi4oVkQgo~O#%;Sm8|+X483HrBdRoT;*?h%^%<a|4*hc#hafQ*Z5hJaFPUx@X_zk6HAJ+*gv~U$=0o`EIE@X%)OcNQ_d#FZF(Jp~u5qC`F<D0CWect>)zCsD;2F^Ft&S1mK}wmDc5ym0Dr>o?^q9hl|DIMi*~!GnA&;YkSGBovrcBRIQ`wTE7g8g3ta>V}D;E(SA{n>(Bw+N9FV<=#MF%c#uCJZJ(I5vfVq#V7c>CQCuHnIQu1hp*=k4f#@5zbzxN_+(<#&vJNMunQv0!wzRR@IQ`M$UW#^QDjGvHtiQ{rw33ko<d%Tj=fgL<F*1FL78Q-x1i$!K>nrD{v~Z6(k7TL*HSvkwy9;4<zL=u-3_nR?IMO{LC~YE7KVt!@Km|G|>jxrN(j<d>qMh+>RFeP;Ygk;+*_y%IXv6Ste0BAB>c-X)gOdvk+h1kFE9kw7Frf;sBsLl{2OK-y{TR1EW<|?IdW2gwABISTN(;)I`w!1deT>AA${fW2dJ@9WQ`<sEY6rIp(cE&K(Fl5^j0}xWD8ktmhj23aI_q=h<oQqhF3ocFxsO&tJ#Uu5{gy1z5O1gH=H@K8)p0AB#hj+()#26-ae<UVFV|i`o2x2`iTOa*mO%IZdhC#%+`_i4o+_cRFvImAQ5vleR24sSPuZmZ1}gl>7*$GA?q7n~C14H%$<@bp3nBVcNOC3qY*A}Wn3hrLcOknY&-7T=Z7CL4Eur(R+{q*>P(a&q!7B;vv9s~@0SAIJM}$N6%)zaDXvDP<i24A8aoa8~UAg6xO2r&_Q^Vy#>)iB%>Y%xO{gzFXV=3|~Q`o6BWcbw*_Cn=)SiIpgI*nhKGzz9k-tn3i3>j6tG9)9Vy-^OiO(hBLyZOB&@z=uya6t^0m8c>XIPcWUMlr~dQ0U6>Q<&A*e@AT#io$nXHh=>c2PcgxsNhnc?2q?1Hj?zrgf=tC#o?yuyH7;QEaoQT%$89PLX6qo92>VijFYU2*bJrgKpv8$5iSA>2}&7y(ifqzp(B8mjeLR`uoWSKY=U*SUIKU|agWzG`1Ucq$x;{{2IdWvzxIMz+OsiaPLX3ZtSp@z0xy;tMxfoGQ00cBaO@P3+^}1eJe-0gY~`e;a4w9`M(UeXo9eek&QWIiX0XW%HQBMx1seyu!ORFv2=b)A`}%WAQe6gKHOhf&IRGGSYN<%faDpEw3BGjZdeo_~YwxTL%q%l+A{qzL$#ERoyh(jNfQXbruQuP(D_zQ~$+un@g^-R|PyXVNkTj}v9LCy!#-DY{*GJWomVRP>=yT{I9yna8Kl*=)6q^~ZB=-hU5b=&4A94+)aAXqMlt)TVH@AmTfA#Qi0ic!qUyCbcM&uV*YR;4!i}aMQ0B!=!GR(zw!olYDyJ621mdrty%WSN}WBY2t=n2M8`MIqTAKA)`L4;9qJ$405@P^lyd-YLC5%Z`Ah8cGBWGn@Wm#Gj>B*5funX^{}Nrv=bB+q1l)nKMf5CFh#hYy2>qE96hh_*vTLwPbi@BTn^QCHF3t_UI!;_?xL)}FKJurY?gMv79eCYh)U?JCi_rTl*%$mpLzZmM-(>vz7J%f9W`@W}iVK`{;M2I)8-HPo1gUV^-0-yg(8+hCbKcxd}el<`k$NoVTp!r^6GKm&cfNOd!#sWlYKU4WP$E%7KX=2M+k)$1ZBZ45y375x!ob$KlwD|ru1=T<T$!`Wfig4{iSG86kxUjxb)#0_)!KASW1B@Oaz+Y=1phdt&*c|2cWSup$5Lw$c-nlPbVVvfOuzvv{Z<Z*`TNYM8f)7gB||8SER&PojoJCJCJfY@x4J}?=%D%eTXHh5XdydcNbk8&cs{W4~?--ud8V?J-Jh`qWq&)mwE3qvLY{WgV_$R-(hY)!QId^qFQ%_uhDDv{7&;_bPnbQUW3C'
    b'P^t}c?;%|Mw@kjC1p1*g)|?Llyfwe-GwOrPdW2APKMW#i*^Y)(^Aq_bL=a!T-^hT+VJ;s`@7CobZ_U_dq8{vF)pn2Wa!3WzH<>I(&L^p6H0>=qn@IaF&SgPfs}DC1J^(Q3}7dfe1uh$>A`-lsG;z{9jH(AdwfwMaIrAh4WoLCgTkg_922z%#L2SAOPC!btOCalzx_>p%|aDBUH4o3D-~WMfpRM(H2>O**DwnToGrs_V80Np+fusOOn>M5^0+=jfT|3BLtN3=z>^^W+b_yb;<ZP$A}VJYMX8lLtN2=Mb1>DO_{dMkP^n>yT-VL-SY{INU4q=|#=Up@=W+(2tdTfM2y}f9!tI|U+>Y#`*YHjYedk5H#g2LOPs{hK`(%o1ig)xmg4D|_n36xy%Gktj3Q>KGUV~{~rZ(e}6S|!hLtlv;Mq7w*n+iphF~;g$xwVhAc2v|(LWH+}+lp!1uZWvTR?B%$W!|&Mw_5bsZkHY553|J8SN8$@x`uQsDr)hgxduD3I7@b<-^b~!?JM^ns-TBYmAoiQGHE64*qao&lS4`)bA?%_V|l`f=TE-%kD}+&^Bu^CHlMP9gT3n|pQ8OVpG4f6b_SB4Xipy%m-{{~ZOwRl>PT!CXZfjXbYtNv0jua5jOW`LD7}_V*;CKqhp=+zj<fLO?(}GGSRtc?M+>HRtSGPYZ3DZ7DWudoiKBYox|w%Kc-=_bbBxzX{Kr4wfloN#k$H`s3UnB=*~f1UB05fJ?S6Z%RM(g^FIDZfwa5O$+uq(LCjR^pf0>{`k?3b=HjYgz@kGMHD6LBIz@wev{~1I12I-l+!>n%bAjwGRb=@0Lfx90)o}6)BuxrULB{Y14c4Fuu{nO-|GKFD&KwTeA-u9`ZzAQ(q<qRGImRQA{<$(0)p-uKR4>rux(QJ&wtAzq{5b5#nA1|p`TKQLeyxAp=8SAbx01P53be-8}(#B6z4{4&2DqZ9l81s+at*Jd!&lS@ZfDJ#1ebW8gbvcEp5VUqy$H|H=B9F_0p|W}`f(^PA?(<73x;6c=wE%DQfE+7u)9XB`pUK147P`K;4cVl`J%O)PW*0ZXb30ZxC4eCKd)Ik8dVcRQj`t~{(f}AK!maDFT6_UwI91OZbhupi@MZJ-%tV29q?pTH9_<G==mRJUR~M`1;w8W64*%UDJ{z0<Z`fH}H=?{!V_l|hma4W74yomOrSQxsnc>V5@orvjXFi_1mIoR9C|Anj-Z}!^IBiBM(<D~x)9OZ9SZN8AZ>1~|Xp@dHNs&y{47!(H(MC~`yutAcmDi6kzBhdcS-e~azGZ8=TA8L(C;Y&;Rn7f8iOtV+FO)d`2?4Me^ZcuaIOZrqR6>dPn@^(KovHQOH<p}kos)}=+qssXQMG^~g^E@5#{5VN$No>NL|?TawQU1n+oJ(!8RpoKjPGU8b_26NImt>}ZaTTYaRabm%-qCA2WgzMU!<|0_|3eumUh5S=cN<Kl23}WrK#I-7Pyli1oXFyD{TN?e#l4~{1bPZ(<6-I)n#cFtX5n<3Xm3hC$ur>F#=|xp{gZx+_Mu27)Z#c>&`jbulv96fGo2lvb#?gIRnyv?8~&w8VE-9iz~F1ZS6^3nsg`qAHWv2Pb4MrO3qy9jyeSt!lCjf<HQB}O(MmwdJP?QprvHa>i(+XP0Q52WZAktUVoW;o6h5DzsK&5gukjyk4ln&37M{DC#)v@52r32kD@8MsL*vauQ5V24RpXUw;Rvy4-u27BZe=ZvdtukX9}4-bCwQodjw{?9R8XAdt8=s);Zhy#%(WYOLXl{A>=|wj)mAD4b&R1HI!Lv_?AGm0&)wfG%Y_e5RXAd<$q(;CsK!stXyIVrQ%W!-?XUnLYsC=4x#Ffig4DluIZ=xLkPpGB!FKZm0_#HvYvw*j+d@J5Lj#s3-$U2j<BmVejBZ%^vE_=#fC$oMMoQR3pkLb@PIQp>n|AR{LgOf54||S^IctPQVjQYeBbxOE(nWdL#YJdBh>R-d2iodJax6m<ts#xC`dDHrLbjb#76e^6hdmzj{b{~s-3-6{!A9O1lB^hC?G3JFj?3k3fD9`zTQ7R?*DFV9;(S'
    b'<s@(puP}t@wF%b6C4A)RHhuT=Uxeyqh`F)-O;XD`68?YN{=K7bksEHY@Bh<(c`fyWwdF>FL&}44HitWuqQPsbukqw76&ZKxNy{+MaMFzJ@t(ht8yb)j62C?$e)pGuRm-pOhYOUR(MCZhdI{h+`h}yO&Bk<XWxO@n`J<}~R%}3Vj2(K{Dc++=~^Q5jU8zD1<gPG7GlW=nU8?a(#49~7qo9B2w6qRu+=~zGIOTc2s-*l&GsLXBh(V5`#=$1lc0LRQ|;Rn+SsOo{Y|0<4myg|`3!l(tCEzBsi4kDnblNfDK67FAwFifIf;z_mjaoM_?4(Y8ClsufwTyk}qLy9?LgU-a?JvY!KP{+}FqBV~>X=o@fp}z8<aT$T=-t891f3o`fAk+8L{0lI!MfW#lWTy$CTpfS)G1PLT+K}a$1tdX(PY?6I#ykOSN65orutb!916$U+Xxr?BtDo&_VG>XdWY?1h)ydjoap8)ksQm0OBdn=IaLO8?zob(yU=}iOtdA3<Oln5d_R$1t0Xkb(C$@=Zb*-U_K<`y2`;xMU9q(HM?s4@knZKHNN1)`tI-!EwtNbk2lJ4V`EK}hHNFuK0>iVDQxzScH&YE<J#|)?QS)Lva`Y?8owd^r$-tT(HIEdSQ7)Dm~&IWD^%5@CB-9;zQWn@H4z;dsiKjJD?r&5S6))WcX*#y|C;Mxdek)NA4GUwTIL0+cDUH_CSMmZ5h(71~pBkM*>%ERt<MIctj+hX2vfJrBdla6RToqNZxI??e($2i0HRT^M<gH#b4QeSe`LBO_CXT^40q`|UX4~-ROEq@T4S97qv3wV_zMM6nd5znpiVHH18JyVU3<?(Qw5{PVB$`$Qi_p<*lr*!5+Y&KbiL0KK64t}DE3|9`Kz+-b%VXzqkaU<PtADuZ-`g0BAPA>Cb5zuP1(?A;Qx2XhDIJFKZBmZ<djKhX}*sNf4WC`_|!X5H(UVM{Q3Hl00()V?^hx8s6r%&Q<q%JZ;L}Hmd`z|!0;l8FxJMGt;2M(I9)TM@)8lKvhq=8H@7&rCd>!q|WtFk@}EqZPYneIv?4Nmhs4U0<y{09H)QChBfs2Jwyq=82Hw#+Qw4Yy~(mHT(<?#g%@l+HA%lUeiH88iY_cz9+tsZRmncxhCHaY`5G-9+I^%hVk8Vgq{<h+`+goUOc=!O_&=S*rcE5^wZT3ryx5+)r#nnMa3EsrHk!AF_OlrObe5L)8pI6#`%5kzUxjltNg9?pQy@<%0B|2dB=mq>-I?CKNb4AoX6yNu~+y$E;wiknf+cF#UfG`RUSzEkp!x3vyEyTqT%aFBYTxTqk;bbfIl1$*%a@i%^(rSOY4XLjRalE3vE`bUno#)izpoVY0V<TtPWDQMbymGANl|$WnO!hcln{^!1?P#>H5BH7yiWIdd2swKyOd+Hjy;f^R5$fnO7XEJA`f4(fkpMzLH|wcQV;KWd;O;?yN-vNSrC-<oaHpj!@*I<EP%vW{RevfwK{S=5iSb#UodMCOL$0ylJUki@yOx5L7i16aFC?5~|o=KnkZC?>RUMP5bK_;040T^48!YL(2hgO~p7UerAA6SamOIsiP%88OOnvH%WgX?83<Z$8j<@q>K)x)XqpY1z4Cv`g)^kpGdkxYf+pa_wmH-DBN@=GujTV}R8``OmbK+s&NAIKf#w3PH<z0W9*}&vi|~NC0N}se-<~3a)@8tDF^~?!zt=!yr{_Z`J%%`a`UMt=+}T%|U;<kP;e{-j-8KE1TG<ikEY6iP_rq>lZcaKheNmCzP6i?s1&G5KYE^&l!CB5YMb%r5I&-<%uzBZ8;{W@{F7|%{{4$zG&i2J7>35#rVN!Ae(?J=_9w8GmLNmrp?$!u^a+zWcPPLxrPgQh4TK2R!a&iR1sYY^dNGp2y`#SnW+(^Z$8-j=jg_9Mg;h=Rdxb4*-CJSj%z80PlBkH5(Tp#CGhl#114`!Km~{URcm0_-8pDf@DI_5h>+kM>3Fq5zdM9k2JL`H1AA{DnSn~6znVt|6-U;VxE4b0an30jy|&BQl94xp$*eg{s(i^i;-p^|H_&zr{KzeOd9u+MjyOau{6!JkL*'
    b'S;7*~^fslNx;*y;VFv&+2Ex571lBFq#N@2a0OzZ;{SkLrR$<6j{*Pov9c;c+)++OvxWSfAQLQi2j05L3FT1s7)7qH%l}!;%$b4o+cB>OiESYUIkl#0kTr;IE@O8!{9K`R06VQUbPmG5Vlsx2z0!YGj$z1-1SedUB<?tlx2csG^BeF0->V$zxL2VgWAUiNZK7l>1wv`$DENxzCd$yYRy#VTLx3$vWGGW4^u3Wd^3;!_jfOXXJ2y~QXTrV<&Oqp@@n<6)3u0RxLz{gf~1?<jj*1e;jGvH)B;e4Ru@|Wn;rgnKPWzK@H^FkMV#RA;~*JmRNH<_8*$l@s|}g+sM8GUxFQ1hHIqKESZ-g-5qXLy<?d1%I;j$SmflXt-0>>i`Ne2NP)?G95b&}~yRMEw(_g|SO0rJe^g@_0-v&ZL<!!oKb=)=x&G5+^C@2R;f0fnrk>~MMi<<2PZQxONV}*-p^DHrD58Y;Zyzp7H?yfRz7g)^LUSHU>4<hg)XFRd=b%TZ{orQtW83da2f%M&J`g#MqZz+-1^8!kM!kd4mP~+}exl_I8N}DYO18K3^C>VEg`yrvx$F<Q*`&4GSky3(*4UM0*tc@Sx_ogoS<MA`m>dNO`oaqYkyGT1L(BSX;3Mld*uOlv{;s3-hI&!p;(uk(`WX<`Jn-|jH9A`&OH^xPQ)HD`d+z3}uip52zs-ro8!~>m0jmEK4P$B_TSqk6^2gujG=(Iaew%qZY9+Ltw*eDqruVrNaFQEjJiLH0zdlz?*^#~iBhE8^7Se(EFCe?-y$`{d}F#D8CCeSlLQH3fk^NGQ9>B^YX48N7VA!}^{^))d}2)mpnE9uq=6MOh=4xpE<R18L08|77>>py+-LF_CAApO74XwIP8w!-E$p6P=pm_-m9O*qRBtN+1Ay<S`JSIIP=h6MB2S=9(9sMg^$nmyKaE9bDMB7yrdiYq)dBD&aSuP*)Kuu%a7hUd1F^M<*%(UJ!JFE^&qS+@b%>EL1Khy#Tr)Y3lR>Um%qrA>yLNo!^^WkB6}ks&mPy`4IKe!GB@V|%M|Gd&8ZDaQt^w^=jtjPw0PIS|>vgL+)Z?IzbhcqQ0j%rX;AZA`5pKni)=7VA66ZL)6i4>dyP|4U(NYKN2h5akyjf=od2d^B${{vE|<Epy7;&Zqc!jK#7w;wii0T4jy&C=@mWv!%oug-tApK+K0#8T5nxss?4(!BoT{3~vpl&Tef48(7!N5bei8&wFxKM&GOjkPg~*K$mBkzJI%cj#QxMYQC4Z|DVouADgZaVi&T1B0M~c(=P~AjbF5K%&UHMWx$ygRm8FZ8w*KEom9D#lzi)lDgpE?V#8M(Dc-1z?P#Ih>jV&*RJ$xuHI5td{mJv1&_{aLwST5-A*qVox)=n2Q7%6Cu5iiKr5ho9U8=byNjo&E<1Xzm<uv&6i|#SBUJ^iV*B!)@4u?xy#csp{vP&x7ykb&UpnPL=6$0)Tl`HZZ!lxJ4++qw^S^kkksQZFrvttfO%#(&S{x!f4DN{DR?vY>}Wu=BD#QA0poM0?<h30UJEK=>Ijhf}>NW*?8T1B{*b6Vqis5tPu`p6w4+T`tz7Z0z<vqe!}^#5bUhAki!hyg_rX2)e`+1vw4%2xukL(}Ha@ZgWxQ`P?d>smM%z6SK+{j9>8+qO&VTN$GfyK$$7u%Fr~Zh?g;lh+1OZGjAqli8YcEA<pd`D1oZSLjNE=hc#vpd4i*@2SZ`bcf7!#sYaxIRDv^Y>z0&AqjBW%g?d#27ja^<ag@W(aXFJ{%5&8mE%r&V2=zkJM8HMe!G&`hNJ~7(imu<`Ur0F_tc(E;pGn<A>BvV8u$N@bSS3=@fCZR#$8K05X_|l#3AL-8pNVf$QY<nk~0*$T$%qoz*-D!ZKXX51GXgty_sJh<il-WjmlXsI>x(Ti=Za*+80SIH9O<B*#F6U23XBDAI;*mX@A|m=XU9aZWL7<pIfEXJ0i?~bq12L4F&UNf$QjHaz;U#Qunij=LxrL1B;O97Zc)`QlECmsa!?2^r)m3ktTQ|2<Mfw)rYF0HGKB}<H)uCug}7~CwZ-vkUD--*M085tGhyU'
    b'L2i38gq`F)RFhd|Y!S)PB%Lp)#RYhYyK)mGO*R{cRI!w@&V6ij`++K26z7`m#9iSAjXpCG%YNHsP7bGiFtM^9*}s&OKeCt7r_JjqKkX{xUE2U{w_k|6QM(Q`B%MW?N+J&g_%H5|{P<dVFP!CVIwv4(TUXl`l7^X7rAfFQJEbS`g<O>%Jml3^vpYMH&+M6(-p-e_M}oc3`slg#gviF$tP_EH@16QUx>65t9^DG`+BV7#DNgRhv)w8G!G6DXYJ9R=y3Pw%;ytg<HuH+@a`pB@t*>$CC9^Q_WBa{!dEpk3|J+%fOUZ@9Wqdin4p{NrgB<VoQxq5x{d1&~X>)pNEF{q?Qyr!=0XcR;W$vWJS|ZMViPIC0CL2St27-x3QO2vJ%YsWAnl(Zbuz2WbCI!R=YI1MiN6?d`p8OM?ip0vu%w?&ag7*=$mhh)cb!2Tz+i7fFfg2Jv&!kQpsPBlF_2w5p%;pF#)x0RnlX}bs;L)>s{h7r(9-C1xte&Fhx-b-!#~SvA6O?FV#EU(ZQ+geb+M$V?K20s`-r6y1DdGj#xzn<CnZI_Ph0lNs|C#TP9te^?BR<S<rdx@8={!U}*RA>Vuk)C1?34=a_|>y^{*Y&mkcYW&_aa&lnn}IXc&TdZfwBGB5&HZef0mO{UJvM|L~}+eo(mqUxr%wTiU%L|?LXUbH);;((ujI?dwam|f+g0h3Haocud_9O^!6iSdE?5=Q(kp}8LVX&CaqR#l3Xu8DUPnd+VCu|1|IFpaG`L7W9&vJMKr|^!sRt%ZE20+J{kh<YY3n*c3G_p1KsuJ1e<#r9rRQDwlB)jr$#!*pn3u!xHLA`x(N@+Epx+C#hO_8AYZbFmAaQ=6Sw|ZWKp%&&{;}zfQMozln{G-Y>x?4J6Js+8kGhyyc=5Ob#@5nE(^##;~#$)+Lxbx{Dl97x5;0lVrMs7XyQgMda~HZtay~h<BkANW?-<5TXguO2MOeNrk75m7mBF5f|Kt=FB=E|{$^;tUkOw|vODO;zqsvRk4Zky!eN+Y?ReLO91uDy@CtoyfmY_jT0wAH?Bq}skX7MmqW3@-neJ$zhe7wz;J&}gkU6^o7gC68-@J<=F`4SPfa2Nn0#pm%$Pa*=A<Sl5GPCV8i|pT1ZwHv-#Di{01ZstIgOj#CcoFT?zbMAVM`1TJqYFczY>7x_{y`A$<u}rx9H2O1m|Vp1aHr$&;iT57HBk8JPFWqvxM2TPz#_8uPB85FP{FhA3rYoA72fMQDy(gCL4k(Yo7l9#XpFjK;Vi2%w!#~8IbJQ()U@Z2mV{hSRzWWp&;qm&59wm~B0OCgJvfb2K;!RPAr|&ILH#FsT)p+gt5E<T|B*4BbZ&T=298N<`W8*JZ;)<!gI32{-SU#{Nv~WHR{RRPYJG~xuub3V*x|83qIG5Y3BraXg8aK^BW9e4f!EFBAO{JURIH?r_4_!nJMqjd&`|RYUknl~eH&!VjcI+at3-tc*qbsl(X>mi;A>E-1SuV}x(}Y16eqo=3~FN%QtBMe_DOrlV`8{T0bL(gg}!rw`cSnL>|m=p=hmM{*5My>$XJ5znzsB#s>z0}E<U@iOPX@B)@a;!H94wq4R}(&&?AUcGxUYXLeO<eB9s0v+%z#w;H1t$DfVA3oTuF451-q7@xD;&^L<kuLncR>^-!m3SS+U<*#t!YYW^K@F09am9jnuP+|s(1qBfJkZm+~D^TLG`@K1<bVQq}c6yr-6GQHu>pOIU-@lO|**0PE*8!&a#@ump+CWrvgcIo8a2(|J%hwq0}j{}z2SKDi#*>FvI@dqCuq%Ip3B_z!UyvMebW^oSuP^c9s7O{fMuSc+6*Zl}dXz@GH-%Cz*BB*+>Oa<Py!;b^)Yf$CP6p%D(m&Uj+-a~o@e;GUoDs2aw^NK%-N>|E1*osq!K;z<u)x7swQD)VfVxfkRD%m|RX{(t($EXQ>g!D~3M^OXl_>Blf&2zsm57(M7b>+M~Hg0OiqY&2!tWMcBIO_Ky9^$sr^_aaOz=4pkaGl2iGg9^ufvEb84WYGr+uKf1R%Xvs4FX6+5t4J1COuO{2XRcXY4H?gJtmEp)uJ'
    b'}TmbX;G`piETI8eZ2JfnGQ)?1K1p+z$-%5`l$Y5Q~0ea6{=T1%(}(j^G+Ihr}-Msatvc+g<*o&bkD9YaAcr<6g4o`lmmvQP4ZgG1m!kQ8Vt+3vmzH*?jJ#}H6PetR*5?v@6^VE+ys|NH*Ijb^Ur)NTNG!SD*>KdBMd7l!4p@^|!Gwt!Ld(aiicju6oimor?V;gt5AX2h5sv3J`W>3HZlauBhR@rF8U$*xvWcNCsAN)G)3g%YvuapJ-)<Bn%FCe$STdB|$Ho8EF<nYOoBgsoW#;_4p94(m;jL;2VG6|ZsNqxmPGm>#@(4rlcG)dwO+Dzhi5DAht_OR3}KIIpT5z8S81t?_?su4VN$p4w7k5M(iVcjR@J`*ms`lZz$`;ciATG#qDUpcV~3YHEFJ|HxJz0s=9kO4s2PPF4)E5W-JuN)sp2x&(c_VB}5Pv&aN{vJ$Tu8~&f@2<@@QT)-l_g29NAfeUoaTDMzx^wouVV#brL;kT(BgEW|$O;E(mhuptQ83RaOXh08B#>Q>Nz4@O;n?uaFpO37(;+7j7g?{CuK}NSyt59m4(>*^N5Q3rD;08-lZ2MV@A0QqrW$uoH5%?^X$c1{W<u|8cf3d}WJzd!H)ypyJzZ~g{p-5I>cZ0U7GqJKkM6;Hh_ucl7VyCmAQTD%Qh#X2N<Ad*m4K1eHY}Ms90h0ysFubQ^FXYiES6iGQ28M}hAS8NUsJH4vi^Rje(L*W@eoQfa-PlX5atm^%aR>H9x%ibhXSRf?(4?)zkx>4_?@Y=;(|i0I_OMdWE+gTH&WRiENL92oLl44g>*b95@T<E!+UR0ggIudt;PZaQyXm3|G0DOr{@z`$$wGEFFTmEf0I$ZH->VxVO4@zhPt0-96egr?B}9WO>kwF@y084lN8a($=2<513%h5+2?(b*gXVj|D=Z^{)2_mMx=8neH`6SD4={nk?KI1h{s4q+@cP=@a@BoVvN+){EyI#b(sv+jyAr!1;n{fMoc=<9J?5O_Fx?ViaM~r(Ltj{c!NLJju+@-&`<Nv|-cTDcb$Ow7k)`}3RWPIb*g0S?YxCfsBZ}EiYXY}sw2+{@h%e|t;s<*uKU`%o7KJSLvnp4GX`)v$4aCD6=wCQr=G{B!_>f~dCiZ{I330rM0|me14&*l6c~8OX1e7OsP=EITv6`n|$PSX=F5mjD^);8V^mF$ySM>MGIdM`QKmR74GJx816hpFy=+vOef~avi+RV8;78%G_rwcm|>`vkAi(3VV1Bp+*mRM~Kudpsfn8aq@GGDkFK+1%1K}(%?7s!}O!c7b@fi#J8Nqgx@f`Z~EJ$N!w_6R@;52o~tID}9_h0xl^c%hA`v&*O1E1T<^Ev}yFrRGkNdgVhSRV$}|Du}<znu=Q6B_of}rkqrjR&Czb|2#JhkMLEc{3~Ku;aoIQS38}QF^q5_kAE@+L-^`4d9fk_XP)y~q(!bobldh@LgZLS=!)mTsNuvrG?Ji$EG34gZG<ikhHlWa*|k4vNP*|`W+o&9SR2yr+UiVE=Eq=J*nccG-iJ+UE-#V-uIA#ll5eB`wcU_ME0bMU1$(63S2Ral(S#7L0NuR`J4|zTEt@Zl?tT;G4}W%NEM%GLUoQ|pe-+Mmfs5zjsH>{7R^qh{WL0?gkh2~|dxt&W3shH?A!-DcI_!t02v)}62cx)Yv;(vQ=W~3AbN@{$9<)z`UO=fHR={VW;0d939RcNfj|Jk9;AmKIfh>EZH=<&sQ8TtVR4Ojk5Gh-XFn-c}D(R$ny0Z4KYD|UTn+wZjVu;R>O!J<*@V;2|K0!$h3oGcwF$DTW?qKHS30spoG$2nqdL2+C4Hbv9#sS*iZy`0w&I94br<RN9P*Xb{PNFJ@>1o%%#o#HbZEZ0kix}2tTwlFm(>etT%i}ByyKTedc<E@5qtDPlb>SC({p;e!0tnw}hG#n|*6ld&71Ji7gB~*`P2?Uhth68Up!^l6RLe7yjttIkF>tc5r@?m7NHVt)XeiFS;6n0Q9D;`fY-HaYtJm(|q~0q^_#pkpECMVXc3$OAsL3JvdWnwBZs@a8{SZ-$8O|~{;wE$599y~j7USa~Q'
    b'XM>iUtvDX+#{zyg@(C_m-ClwTDtzQP*d`i#&?C|x3?eK?C{!%G#%#7uzGw%+LG`@NN+z+2SP(#bM(6Yd({<;G}e#-Yujai$M2v{hKi4eukvlM8t^keP0zJ~mEs7E?#+KmcDfNq>=5gvHA8njb-UD3Xy7|fHZwH#1&+iEdZBetop3$@1P9W=`46q-H&wF{1)J{SKBmAOj$e&rtf|rk5b%dA-pKqx-{z?or^o=&=XO0^Ocmsg)w3XQ>|w!yGUc{9P>~ORAL)QmSk@kpPX6ASajw1t40$CkuP=m=pmCYChs)o;+Q!J`n3i;=J)%~|U6d@d?`!U&RSxAx8}#;I{kVX7va2cDWGN<cp1s@PfX7{W0EKjFC-T=OY=`a(Koy&Hc>O~!2<;%e210$tVslKC-c8Qqz&UlvtumO_u1Y|bW@*Y1YPkfk4G9RCsS@F~TGIOHL{Lx!e3tBS>bBSy^I1D;0HO2eR13-GdOec={=4-;G-jvqDBf~+udWc^f*yT0)MTUFjX)CE#<k6sXQKLKc=;pvw@z>Wsa&f~vVCs-bZuY^@wu;W0aca_m$I+T2hSn#X^m>z9Cx!pT8=B3+*06sv%NUe3{}SL-6RW7MeJh$e32G{@1`|jAYzB3ZS1OUV<J2zl}QVPn5O?TP<>xCCGI+}PS@3k9zD@uvSJ(A9?Q6Glj@S#X0vOUH%wD~*HdtQw5^SkP7<<BJ3;XG3!<DI#B2_bx3pQl8AjtekS1=XjVdN%^CQ%GzK|#bl!`0-XQ-%F#85hsO4M->24W{OPx8LZ2uo_BJNCj)itkuPNy3Oj>J#GLN2=pj8R?z(#sZSL;JXzyg@``g$fm7_uo#n-wIl=oJN34!5T4Sz*grrasL$WY4D{r|d!~AfuroK^_*$N5D=DGnd@+SUH2Y$ZX*%^tV~S_Ek8DrDyb(E-&0jey*>hR$AI5R`ATH%dFNdamW;&c&Lq(gc8nFqR?MY=u!Cb=}n6>fy<S6d}GDi23qjId<kW{WZwKBr9tSOh6@*xy^dTTrhb<wceygky^0I+mP@Rzq>bqtxW>B|thACeO~?g5>8Bs!Hh%g|w$fg6HAwuK?gVIMDlY|Nf|_3i>eZI^^pPQU1rYQR5FNVlY;hrf}&g$GGFOl1~8lE|9#!BSWP-pq4@!+u^tSTftECCzDrOntiZD4EcKOkcEKK`yn<tf=`#G(@g(XHJiVgwo07HEUMN(~hk6CgRrS)La>LGca`%11jsL^~cO#5C@!`e4basl`w^n^+)?Qc>%+&WExI!y9@_V<2}txi=oREziF@QQ9QN^iqgE`*G$HQDE<oTK2X@biLOgaU2$WhqQ~{Iown-$&M8p|QHvTS$>&T|G4^1uq7c3<*ZOSPP-eMVfT<7)oS@Uh1hNBlOCny$WDLu^kXxC`Emv46Lz9>BTtH58`BJGXrIlZuZT62nLv$_W<>&n8BJT|x!qR15Qij7vux&khPWybFCU}$AhBnfZ(@NqHC4fn25wa<cG^rb<Fe_2Z<wY2U$~w26`ZW&8KrzNpDU(vY9<fI=l%R<`Ja^P7YngnDAt@`PqMuAwSN&0u%RKn`eP!-H7pRwFZqDtZOe;<|BZz>pmte<bsF_qWqv`{2TomQo0N;jnuyD0DW?5Ak<{6{7P>d`n!NgbNs+b)LCH3yAsE-5Yl343+TFNFe4@2%pJ1{%ROSYWMM@&EwDJXM_d<Mg`?w@tr@0{&}JVU5Z@m8_Ml6}JO3s7fdmljIh*-5TMb+wA&eqsXf#5;hjfs2R~HxJ*-jTLY+;RGThdys*8O=;qB8%^dmQXa=tGeCS!sQ(Pee1B2D;ftC}gae8$x5v^IMC;^w1;wK!J%5*GNFjMll8~mEsS8X@K$RJI`K`!S;*o$pe4LRd;hR@Y=#PYWoQo%S?9tnoUHz>bF{Nm}ix%_koXUBs6m@GA>QH3Q#5@}`G{z5jlROv^=;=kw%+N?+&qG2&5Ui(BYAA9V@3jnusd#LE<MR@F%0k0#Z1*t(q{_Al-$v&CFTmLo+^>gKU7$u_^~84ChLzb^eI{4+*=eDSdNlK9;o{a{&*E*d*EIW-IMx3zN+0z'
    b'@$h8V<T;K+-3JGix_iwdGQWxQ~KMVw@k?&s+6qdnI^Cy?eAQQZWl$28JftGF;Y7WSR1#}Q?98R3-QZh9d(+$)ND}+jRP(05jz3_Ah2FlOL;OfQuQQ<K5{?DY+pqJ1;wWUAE72@5zy7+!}^dnBFooQ1OutvgNHqCuTrSBG7)Cx{fC|BZo&bch4_zc5F2qITvcl8RsD<gUffIOp26ur?Ja7BPYg8m)l{_4p6T8E`2ZJy*V4cGqPfT22PO|qP)h8Xa@w1Wb9K)i7aZ3Esh%ZHXP1&2*jOG!eevZg)ouyp$}za2#MzbSH?+(1~LrxG4V-w%cyTGn9^DU~wKL?m{Y{sIG>U0tGmmR}6HWA{kqaL-*N433Gr_JzfFAI_BQ5+*oxN?q`HeZ=CZHN&r-%$Eq(1;{L@z7+^q1)Q3>4s1;Grasa9F9q0|mptM~H~Je5##J69857{PXJiZP0vU$KD%8zr$|gxRV76xQP#eKVhb!Ui8?j7SIoshv@;li6BkMnD=?n1j@k2F_^*I+mLLxl4%GKHBu>w+QXw|3aZwm(RY_c!YJFAhncu!}`ROyX301<7P7x<Cq(eKUCeT+l@&v8+`?H)e+SR%z=PDqCG+eBisE_0e|?p2$;%a=z$D(11}p*p0_0&5Zhrw%~*o?qT8igfoOUo~DxffaqaBvDvm<DHN}WBPcwixKOff$lL_V=3H#tx4Q%ckjnZ7(m*OvEJ@}h>Z`>H>s}lGgR7KcinI#p!nRiZuhV66kf!%2Rz*1T#a~0AT*;NsKzJwbpYN%C-25q+B`R;x_tAF<x;c+wg@ioQp&sfN|*|)yg6xkw_<Lp$2h&Ap@^t|_AK2-$;`=D-;Shu4eL7GXQGa^$5CF|jDgM)`2I<C>n-8dZ38&wVh;?Fa&|ezc?Xbwu%l;ig*}g!T^++=^Xz1v;`x|DwOpC;wD@E>N$=;-;}gn$LA#)+<;*_y8?Y(LZp$@yeAI1hHSXLknyk1{V`<#}Wa=`(-MG~7^m0YCA#mV{h)ZUUD0H`;M5F!!0hB5N!zFgm_jmL#<fPxGP%uQHp<Z`Gu~~09sD08W*WK6ZQO|2I)MEx5B2%2x*h3tPJhb<)snd#sZ#Q}p{75Z3!yg3Qaym^R)rb103$lEpY~AGnbS6Dx8;W>l#QT9=FzT>~IWViPC<jfY_pq#9DaZ7zat$T)tfFitRjQSA=ch^@YV8;y_3}f``MQ#EZ=f6mBjMp-`gsW))VDi9$>B;u1tSFFbcly#7&RfNwb}7qzT30!kQ=7X#YzPE=!5vkIfb~+4k06^Q6FbD3lj0HS@6Bysad)4c#(hahMjxKc^=N%E!DXS@g0;+<VLRC;pv_y!6Cg|<v&B!J5#3RWPKy*5@F=($l1c_nTg=GVt`;A5=Kf^wQUGGI_5381~Hno`O~GrSOY>t9~yegfPn2S2auoOip^|2Aclh$ffc5I=R2%U5p&T5!<YCs06OtI8&h}3E%{&MHVG!xuhD6bdQvD8z9ZSmWV&`>f{JTq{~KYq7W<$a8Pqnf0em@IH>;}cAkYnXcn!SBYkcY|zhE6m(k&x;Bz}a2gNf%C0TgD*UnLb~Wm7%h>5<BPmL`P*B;&{xHKrEnJ~foHW`E8T9X+1c-4u%N${oK{WeTmCHC<1c<-gxMGI9IbDnshcb+77YQ*;X{piKktNC7f(*cBR}HD-;AJ!Dc2+{qoT6LrB@IEeZIjW?C{Rg|tjCY`bW3iL1DzuqtdF}lPjg=oQCRn-KM`w2amp@5d07xkGr0bV29&DyA-5^^wir_?#JroNS#HG-O-VyQAQg3WrEbu?DwL>9+S&O2**!gG;>Y@rN%kgb^?V?~Attc=SA!UY>r*&vMt3tR&j;}E<^Afveh>L*>_Ip~3@Tm|N7X{%Z7l7(jPhCnKLUEROrQjXx-Rnc#kf4^%i#J3*ws_LPHnYZm~hT}Nc8n#5GNdE*{h`ddaaZa)7m3YZ%ZPaQfYs)(nP&0=`qiggV&GL^yw-$U^x&syj2YLMU^X^;PP-Xoa%m%r3vicx!1J*Y9-6_yl$rTnHXy3K&ZBvM%A=Cet^dS@5R`3p28IY)t-2'
    b'aY^{Gw;TQ^RS#1Y7PxY-hx2Vj749WwC;3d*|vx^$2nLs~)?TiKp~|>oiZc`yIEs9v9Jyba76VmkZ_QqFGoTo-8c9{Q&%1@!Vl<_5^6Gfvi5e<K0W*&`e*P9EOn&Tys!c(fZ7=_Ts>%l#TG|PDRBD(DyyI=uo|f1=9bi$|NE>g8C0csHu(gTvBU_(X16YO{!x=gni1vz=2{os{M*%M1{jiswKCndcESZ?#{;hIaUsK>bgDtBFsFNG)7!7J!>tHFL0Ypf}Pgs1Cohvv+xlcr;V*Yt7yvewveod*oc_|#84u4ILEZ)ayY$may?&)mxO5ea*JDV0PbHh&h9!RIQul_GA)iC4qD!6@cV9>{#R1Mk{Bh+oP~pdb6Nq)NBKd5(A_)%V5)d#1$xbu@kI$W8kxEUeeZ`f%Abqk7txFM6ESr0z*t0j4!c;FY!n2>{_}&K<sr$I!c{Lh4$9~(4wajdS;*#!o$;5|c+R0RLS0eaActma9II-AROP~LPqfTK98}4oVkM`3lF~GGQs%y;dcxNkF2GCs((q#4%*P?Z52Z|Op-MU#tsfb^Hs7b*VRZ?#4}|Zq<c(2?&YTmyr+-$JG7-9B-(6T^7yTXi0)&<jQ7T_C?~wn~X`UbXxmcmn{Nh=8Tf1J|7zN}<WgTmFzdy`o*0)(HDQuII&J?0iTAP;>t3zo3cXjZxz$hRMrm}1kC^PPG;b(~f_D<BZEWAyHn!<mj+7P;^-9Om_a92MesQdpGqdJo)OYQ^2;i{Tz&IE-&lQkp2zV-sCCB`A~%|{(pSv%)v%I<{y&R;7Cyx!p%H5J`@Q!2>2`TCjf&A@}5n>zzg=~`qf32VZYcpnQWyl<_#XthQ$o!<csbsb$+5ybVw{f-2Y1Mt%;If`g8W{Ka_&t1H@8kAHbo%U@<*HJ?^nE<ZQG(WZ*Ot|m3k`uXGA|2gZ1crG&OvW3=oVEoFw#zNYI-c-tMKHp4bh1F%jC6TQ=s}gus%$fi@<B9*X5tiO<ws8ls;97B7#n#^x(Hs0z=q?E-h0%9J-|}mFEv-XfRm)2q!s|w2xNOCUZ<y#Sxv)vCC#<Qui$#y-i_Hnh@4i!8D1Up%YdX%zMxyi#{iZp_};loPsyf6!GBXg57^X7rGo}RKvw@g<8)zH2MQ79^4vXUo9ejJvvB4ruvfK6p4gA{9Q=U&*?R|n3i#U&e&Kp@dmSdH`wIdLpoaP?&=TE2Ufers+K0COaDfryk>j`G1~YhA8UIb>$&Ng`x)J-?d56dJ;42SDXcy1-;+lK5SUSRgyQ!q76J$(^9>fF?Au(Op#bwuJIQ9`cjEyIt*yT`$f5_W$qk46>GxEJyZjQPeu%C%wE@n#&N&?wrUGa!ipu&KWQddx6yPHRGYU)BqduK)rTL8e{`Wnj{6Wl2zC%rGXZ+maxUso3`ck7VAEL!uWsno~IF-C(sSJ;AjGy5S}8`IQ!=df`1J#SaSa@!e!`SY^cDOIpQ5ImQd`5=O6KpEB7f~KBCHmJ+7ti&J&WT@zjNP+E^bRxRlx&O{c25|wYm<T#f=;_vbm~`J@Tt0sK{6(yU<F@xC0#KnwoEu148$JK&%)-&s)S_@$g7N)UGjbt24#aaNee#_N&4RN5bTDeXCbueQ;Q5Yj>j7h~18u>STYjUYEAyI08v%?4VnKQseTqZ=j4Hu_%tsz&X-ahS*{<z7jewoBZcApjhzPO`z?R<}a_LU;f4I${muTutF8;$zP5rw?FNC}G!@lyF3<G2Z#iIC~C~bY$S%(0==*xamau1jVgNbK#+!ZvJN~z7kv~HGl1qL0%p67t&Pc6c|D=i?fKQTbptD#@$8)O!KJuQzzo|Ubp<C3CZ{IR97`4T}Xk@{`L1~ww_eYderF0E{o`e9Y5c6o>FE=-&^$o;U%P|r>jE5r=VvKhA2WRm-V(d4u_q}&9<6#~G9e@D^~cA|5uP7u^c>Z&maGBIor&mn+@AXI)=1xrs^*_3`M%FUuSdZM8P;>Qb7o~(T|kC#?9{w|D4)|?T^3gA+T1c_D}A9JcRhFn@>y85pO-Xj0?HDh9A@X|Zi)o6{5m}1fYZncAIvVr$=1rO(#'
    b'`Wfdgo%N<ursml>UL_be-EL^0!l`De*~K_FV&wEaT@nl2$+lgon2<8SCQ{QsCnV&>@pBtWnBY;>f&ZE@N=k7sEz8imnD4?~9SuZROZ5P_l~_Uq#C`8P&w<---abzc{)O%tB8Iio&`nat`dAF2p1jfIIvnx=NJE04w0oH3tXr1uK>W@H42R=U?oH0hN?*v%8NB%EYyZ~g6(FGSR7Nzu#Yu!;M|xc#!Q80Wi^?2;pY=;g7zRp!B^S&T<|E`Jk0_sWF>_@B+{Z-SgK4*MJaph9g0Z@W^EV^BU&PHTHH%N?k#smlxm#Wwiu39cu!!<wP(-Xev3&B;na9IU(-qXR&N?W`7N<qAN`(Y{q2qJEn>@T0OG<|7EdPYx#6!>3h!!}CX7Z2w=wfiRYX91pV6d}ddBlc8VL;{Hon!_ev0tOchsU?MO*IJC;-Q!M9o%@Q^T`d;W{3Xk-g%8VBuQ`(A0$|4E==P=oTU^MlfO(TY9ln!;&<IcC=MJg1)NLs`)(aD@aFP%Iedryn!J>zKTMr@NWukE)IPxFFWoejfb0LS&&THpK7+LkTfvNPP0$AF5Ges$tq>!A_~VN>O=0MK49CGnBhG(P^}ct&$bdf9*^;U2B9m87g!UnniXgrAKd%@>5cp68W?(=nz^x!n@cap+_LNYG22~KoaU=Oajjlp4H`Z$427ad|c8c^*LAaL;@g>?}B9rEg544Mtpf@byczi+h^=&)0dN4um-e8XxH+em73=#`2-4(l-0oM%Zz8}874>t0l4l~0R1%jdzwwwtbYJ$|kyS*2}jD&cSIA0Hsc!<ROZEplJ5%st_f_tsZGwg2qhN8j2)8=YNEvini?vtk%k9+YohE{u#aqgs#=<oakmP!I|sMxbuUB$Z*rOir?$!4$m+_u0U<&0K1Jy%Pk8@OnB(<9PHJ~Ge-$3;a{QTu4MV`oA&S92Fp%zc({=R8k}bz<muonqmO;e&<nDJeX`j87{kMIwz72=&Qqwt&A9R8X7rCh1M12a9b86DV)1zVe8X#|5<6WIdKLiaaZGJM%<yHec7dl2kGDFQv!(L|85lD(5R>YfMN-=#Z@fP6@g<+iHAddv(XaJoK<x(ygGixp;aT1H-|}_)f*KyZ@n;VJh!l%ddw}8VY<dRh(25T3aT6YcVT$O*G>gp62e*w{n=u_l4Wtj@SuYTS5@n2{Vw^(&%_=@pX{xDIb%t_+DNjDzxP*7|s-E`RGnCpgw8VMiN1nM~Wr*fROm{Z^fJMKc}XYs#yOtTB>YxzIxNVo-On&McTgYMN$Zl9CmMlp7oM`-!0BGCLbtmV7hQ3jj9YS^RCHRc`F%X%zM2-GWqFm!J!vx>9B=IqMCm4d!8x+;M@fRhR?Hj?eAAStW0qgf3RI8H8SikAxEo$$V3bEu`#$bC#7pFlqL82(hSq4b!9d-p8SVFbfx%L2?G#8#t4+ER-mGg2{4dFv~HNsT^M(LTCqlXwU|=YLWc*tR$Yi31cwNGg$S{JbBwM2vuhyt8wN#-Ma2g`NLVir3}VfOb$&$~sG~RO8o)b@fU3PG8ZsacC0`jv`=jeH;|i!RT7pKt*E>2CjbYO(p@Hp$E|DY?)=0Q^BHqs5v$AjC+`e?4P@zeYEF&EXP@Cpm_h-5X+o=_$NGoNM)phK>dqsqlrktTGOy_QpXn1<1!v8A>>PhU!aOaf1!lI%HfPwqo4Q=R|Z{40BeD4A5dE6Yaa9yk$*CYkK+So7uiNtukHQW-rknBcNGQffgq&d~HOs0twFHS(c@tOn7cw$8yPGviyx7eN4s!<v<MZ5~bsAGnrUS2<2c(Xm~nF7dyOnHm?gR#!V)otKwW495L9LQBEQTupl-uz0xhcl6T!h}a;AT}OxQY$>!v>p(Q$ep0h&QT8&{pEIHxjiH5RI-?=)IkCp=frDx*|}*7002Q&%`7uQ+xIAGfCcqFpX(xQ`~6BhE$%ASzFNSnTg4xCZ(@Xjvbi`h_2jvVeU+ouY7K27TehOelomTyntyvOUx+8KYRWDG+>v_Td%lANzW0MdutGpP|NMm2aIMgW2$T`(O5`izY?9^sa#rLZ&p~LK^t^|X=r-'
    b'eYm{b}f#kynoLzY}z3lBu_WxO2F-8BB0k+nvG(j651y)$0C-KsVw*!`V>NFNr+zmvuQlU13ZCvUQ8ZC{Pg&=T`*EqDSBfsfDK(}>C@@ZWjTzTW|v&tXww6lK~2At=MSy3gy$nCk}t3c3eG6YF+RTP($8+1_=by<p6s4g9-1$dV4OSt!N@IYy!1sGS{07IH!s_iE?XOaH?1tF)of@@T)MB$oX}Ff(Gim-v)Wy%Z_LlZa$mmwmC7W|A*SwoA_Q2$AAG!K#<vGxvpBHc9{@G7A8T&O31cSuBdMH%Vy!n~`&nZt+6Sl6rP4e<|-pmd5<whlKxf0+BWK3*E<oOH}awfSW=ANG3U`S~X)!LxRlO$=6KqrcD44`3q0Vyhs_v{f%q{-c?DacLZoa@bq93L3C`<VE6{@mF(%vQ}wrNdV>+>>s3Lp{aV;hZ0!vDb6_W;tnLk@G}T3MC#N4A;hi7#ieOBl&x(kmn$3>puCC^X1!GHMSQp1y2fQ;@*}#nzh7!p-ebW|ULB|7S?~z@7#XD`=Ey;|$Xdx%BfLdvAS)227E|r(o_s6*%LvekPZ-R;w9z8DIRk5Inw1_|qmNXKnpdIpgMDPeB^EHRb@!6vGwD^c~R>d5}fI9B0vyYga4fD6@ZbIM5y0qnO9bj-Fpg4QK26Dlh6U9~}#ff1S^l{x!xwyv7&Y)6_FfWOJzF0R&1pBSgv`fqfx?S;_vQ=XlY1NUJNR@qGQNJ;{y%|v<@}xKaOGH9%SnykD^%LDaX=!~k!`#z#TTfgvy2Z}xp)H_Y&qLsPG=X}bh@-BUpyt?BPw6O~Nf!Dlqi=&<3V=o<kNQ^%Th$c-*`1{4wPCNdT6CFJt2Zy~1IxJNi!NgcR|?hliMYot1TFkdbGTkjWSfPw$hrP%XWpi2Miao3>U@^!umja|ijO(I`(d>bkx!N3-YC#@>C_tdEeD7=;-@Bd=^;DfT80zWv5+SySh4=Isc4e}!_zIDk#?3k*u#}4HVho0pQalRrcUD*3+Su<_JXrq?t29$$w4!!B<WH}62kc$Yi+41u2PTq-SG4(%o<C+&79ZVGD4W#2j-2zYSr{@DI4SJiQ;X?z7}!`O2ATJ;;YxW1*plGR9V&8dFWP@T+=RxUwzx#UWYJkfp$e3q3*n+E=7a+!9t<P^fXyv&~vV3A4wu)Jg3_{)UK~h^Q~cekM}EXd#T@{6tE}^GE{q1E>P(L43Me#<CH*3=STd57m4y5<lel`J8!?H4jgC}3eXCJ;7^}96WJcnJf9PANW=I>nZK(bysQ*K-`Ko#%N%g4)-*w4XB`OP4Lvy@zn^$my$nC>-cCdcHCt0m6tK>S_o^9XX~W2eM25-xwp30(<$5Pd0ikoz{j&-YCxrI__wMa8eV(fUft>-fFG_~S4Wjh2v?jv|MBsyxenP}uez<0x9f&+7o!9O2LTLnN(`v{Cjm_*T)3$U)8paoXmcFYr3%my2_UeJ3nFB{%<D47bnkHQEi%e)NY*gdh*5|k}XITrw*x=25nZ;MVhKiDB?n;Cso0)gYBiXTvNSUJtkV6V|Mad4t>@8uN`x=G;1H9a=1SmB~$3$;U9=G<}5IbUZ_Hh{UL<_(|Kh`OQt8%-JI2k^(gY~m$AUDvpc{IQhCqn%96(kpdvdK9d!G5>TbPV)0nx%JF%s}q#v{gL9RrZ4(lXOrEzS16|^oh3_^zz5X4JjVU8{)x1kdnj=_MN&TB=eYE;Cq|16m95?QqGLc8LiwGf?agoGAC9+#vSZ!H`zu^RW!$!@IzBAXg-BKEi1~Q4=Xn|s4b;!zWyq{Vs&HLVG!Xg&~XQkPwaIOzcOq!{YR+F41X-e^wsZ7-gE}y=~roq^mX<|i@!9ZSJk{(gn)WE|9zolYxdxK!N$F;ODP=u3?A<AC$@BzETy~WtvV1;uNxGBlhfhD3Y!_(cFc?g0J#d_31w*l<=amZj*k`ggG&=Pg_xZCP*b!C2()QW<gwrX9mFI-`gV-!JP4TMTzx?0tH(oXP<ar-q1<S3U^7#NSkAlf<$rR)TL=E)MwYoT#9@VsC@w7~6Se6U>t`rQaNLJ>`{XXpd)aI;FiaH4X'
    b'Wy4dT1F<n!y<*~3kW^(b)h5ax4kQK9M(OJEc{xufH0L(oTMFRJWuK>#KmTP=NhWN>8A5jWokt-`ks{Xpqd8ie&$O0UEz2XfgPxztLL6xZ5h<BJF3LI#KZ6|U;>o(JO0eH`bV@~)OS3MCb6bwj9F{#Rs;LSepj9McQ5;GToP&Xo@`<9ZvU(%roYp@AW%bJbc_wyk$A9%J)Y?I2I+ieMptD0MNMTR)l##IQwK-Yp>sXcsGaZlIAYcIe-v~y-QA^$%*HanE1)hwD5T$+3B<uD`>~T4f6KJ$Gg|Xjw7}z|Yla9>_3$(%8N~AjwYdC`dNcc@1X=grtQ2rWN^pT9)n*v38HMk3$MMMTcm_l_L)6f`q~eac>_;?0SLL5~QodjqI`*>tkXT+G|7fAqE+ZUU4g1Qv58W@#X8A4yDFn53v^>$GVH1fC0$6mJ{9k{wU>VKO;+SbF^wM$kBQS^&(ozHbGJfs|ltDY55%sbV{Unz09F7$EE{MG(Mt(nedFLA+{ZFfKw#D^X&-uIXX-9;iz<2ga#;~}zt8FOP^NbQP!FlD4mxBLp!%!9SD3`A@^X&lvO%Z}F@}=TXxiV7)t6azj{ww-nX^K+h$`Fqjmh%JT+P+Rw{rG=I`&LB!M|^{$*a$@QH*12+lu-e`*~i2a6ZT1{7H{pHe+-YQZ<F*80dPlUaz0$sxmPet>Mxd<pzFs7mmKtK`?@21MaQs(cju9F?4&>O_LdStEbFbVv*-ZVha(6-r@jRqWY@Y6epQ^I`9d6=KPPUJyx1rXyqFxjf0HiPa;R4_)}u4O>Br}=6~?6nDs5eJ`R|`3j+kS};r?XRF$a5h9HSBG2-yab^0+*Sx|fO{&N_Esfxd8LHF_WTTyoymM9B<uY>3dCADzwBixznJdIbBBE7V$&JS*1iPBvLw4%_{0<4dt3O-)BVW(%Rps6nhrP-EfzSKmHgA1)W;ov*};=~HW7osG#lpZVH+3Q=XMSonR53;6x2qFtUG=n!%h*Q`&(mr%LuH_j4r-vN$pp|Aq8Cc_T7&ssa7oryhx{^84<ua#i~v>&xYtVP}b`!Qvh=={a6k7E;#*RFzBfC7ouOcleO_3aqeJ6GNGJq{UEx}aVM?Na9|ueTox_)sgGlX4X{df+p+dI(WCuuaj-9_xo_23fMzmg0t1q#*&n-&<{81k1a7n&IkSTd(>%Oit-Yiiws`V|#seYgi<_h;aQyc+w=@<ej0~bpfR^&NSXuuC%C!E~0R&-#$4-^X64ULq_4mC;?4~p=E1~eCixey94x1F^&_+>aPaS|3F3<#mjADRXS<r3+k%F_0GvQ!qZk-*Z@9ZNtBiXi&;|l<%Rn@9YYEwYIEL{Uor$lYuVPbOg)(gETGoTedoyAdQu37fSI2jw<ng~tlmy+-YR21gC@jMco<LkCmqVfCCOkO_C`qFy%M{C-~L5Z`sK>bCnc&ZLwkYo(}aog!7NUTwiCS(<JE|_^)XU3xQ#TVLd6UrPd}fgAJAo3MlkIqUzql`RB#4gZU1(Y*F3?V`2_Ir@wD6&i3K6-feo0qOOhpb=!DEU<me9l&XIJ7of`7OM{jEr<(?u{imYD+8ibX=NEa=IwB5x_W)$wc&Pz-dDm1N|H6B=i*Nr3iCQ%yKh4kZhxb(4eV$c5s7OLv@!17|&8%58xp^ZZD*>ozC;woIgOO=!6JMK-=;x?F?xFX#Q^-}+Dl<`MVWA<&sPJCqDEnP|lviMh#?~FA?7=D&2JrL^0Q!=i<0q!>edPF><aoy7rShlaru01yXM95OX^;vJ3Me$kBL7o*04u-xwRUqEX$bn*an+$E|^L%$m4)06nro0r$Liw+*t^9ctN^1A6sXTqTn9J%_^C#~~Wn_t*YfU3PPnoA40MGfVVPTB%Gtl5-$y=lx|Fcd&l_h5q#UprO18nA&TK0yE*gu%v@UuigHjis`c&J{1yu<eSf<D0&DSLlHSsm3oekh77SjUjkGxaT;^5j1yTJkNn1H+BO`C(r_x!Q2JkN?@0Cp2@XWG<3MuHL>eaBoG!pk2a%21W}M!|Vt7QJ>d+Zgh!|nT?X}ana+^a<eOG9d(A<UjT-'
    b'DQ4>yQFAGENSBms%$88=njc^-wrem=o-o}C^2DgZXCZ)*i@@R!$iG58kES}{ZQdx~~F<W{m1DEFB=tJG`Hwx%Ka|t99e4#fB`6d<3WdCQdV-Xdjd-EVP^_c^isPUC^jm5~pbP0Y*Q?O{BUu*P%UeV%Gql8i;W@ntn%Q82RLoc~zVXR$Ww%06uD(Wu01cNjg$r9U@XrpJDK(lK+6lywAOPy0T8$#-%=S9S=H1Dfv3x;<!kAqZ4pCyB9F2pbOu@BzG;GdltaG$&A+;46l3Q}3TvlW%VIy>!5wuOSU;vy+WYR;=r0|Rf>RyY}eX(=<a*Y>0X%{LpQ6_T<!7W7RVDqz_H(0DHH1e9<o@s8<p1hn~rcB%M?yaS^$ks>Blg^gt&&iavxEdIf-lgR2orWox75^`eL3*Opav=1HFnU0`$%my_rb1MA&H=11%2=J%T3vYPbK{`XbE$SN23$JBfto#vp<jWf6=P6p`Y%&XEOq5?=(biVAYcs`ZyY;wq8wtD`FmpMyh84c7yXu==G5nPO6=NFK58VFuT>~ReaDTRmszK95KGoo!QE?U3p6jtu|D6rzpX=E2>1i;pX7(;quf6XDCrxlK)Sq+Edi^=#VAgkJvF-zX*RioJvV{&d?P$egKM?J)coU%mLP8|s+Qio!6pKMO72{0v4g(bXS#fvB#!e|HLgw%{qT*5@JKDe+B|7|{&lk74a_ScX02b7BqePRl;hCT%kAf!w_7y2me}gi9GbDf?B1E9y4?gLB{@N?zxoOWgP3;Tyt_H0|tKuHk(yd9u`##h9^DmzpNp(d(QZqIIv{nT^q!tWeOgpv~VQQ4obk@W(9d^sOS_Bw5F>$c0+(f<JDB|SWodtt>KvHU}KiefwU-yoYJWv`rSNOQqzsjfDe_@4aJh$f~R!`;vIyvPjtcI#%;K9$Ty}bmSIS|-_ym_A0Di|DFkcvJ@zHyGdEg{acOVB%g?pF;WIz%B1AX^R(cYXDu+=kieCrV)y)2`A23ftUbIp|{a_C)u#x_>EsRLGAnE+ly~?Na$f!vIDL(xy$vaNHN*Kev`Y`ooIS_J^cGr5?cNcEC1P3hEN%cBfiX_fUB-FTtzAP%1xYQG?Q{8j}YKGx(b>wqpYeP;U?wFs{J84IQ!<R$kd|u1c?NvWD3uuz9re)T#wVtDn;IWsg7Mg$v77Dla0-k{;kecFn<w-x`-aa>V<;s5el?fJi*N2YcFSt8QqKIw=LGzLcdgQ&iQV^LWD?o|O>715<_oumkrP?;571DJsWhOckvF$JzQQAr)1XW9B8v*8c_|lwO>mUERGCDe&c4HxyUn6`7$PN<(NhqI=Ed+=cmM7E>X?88#?K7=32-z3%6w=A|<O9GRAuxWYQb)YyOvvWXr3Y^@ycW3W=mI!Go`yfxF5(|&i31?4X7X{;c>_EW;AFtTBVJp38`wfn``l((wd^Q{8G;-!;hgBe5v2gzSkY^Uyjh~Qqy#nd#eaM01KQT<UH_44EDbk#xtaOew-GUp(-jJglv{?5{xuX+e?{C7i7^&Hc8ioqp#PP4$0J`*hg)Mb1Wa7<=NX);GJ)C`$vYL)l++uonxN5RE4pgIPzi%Z^KnP@<6e(*|hMWU&uc4vTEtJI6+6IWtPKVfNeDrVYlyAta$XOcHdBF{%ug5ni>I(}7^5%n0GtUBo>^zUe7G6@%%WitYN2V?at|4`d8K?<v5soKW%iQavzs91NA?IL`5UAfR)<ZTM4R9^kLtQS~LXbK|e9)^rgels00=UKS^#FhbEP%kvG3YP(f3&>BiU_C_JW^XF|$*Le@8ScmCJ!DmMJsdd;`{=@ZX}^8v`Ev?rru&*<+{I3kpvLJjmU^6d@%Ur8JKdNEivhfN52_QCVp9G4K#o#MasVTmUKk2ym1h`L4eNQ!G)ParJPSpGja$k)w(R}ae5fj-U^#z_<8O6*BdFG+8txDlrE`E(1?YF11wovQ+QRlxU3~-dv6ZTSFS-YhJ}fphfelmUcAwa;+J|rJ=gg6Ikzmt=7${qMWW=rE(A(-Z^scbd3R4sXhQ4f^f3iap8iveOzf_u4$a`;Vllds|zUSxt!|'
    b'aE9Wewc2A;%LKqy+iQ5Xgu1kr6KD3H;1U)kj$r#xy3MO!68-;hgt?{<Sog;WD1$7xBET*^n=6v*E}4@pFlD=|tzowPeVdor&XZtfqh~w)_&?f&SH{z3ZSi>i)gj34WeFIunNG5x&8Jt@W})sQQEdz{2aS`@nsT+oXNXd#(J~TF=0VrznstM+0uooR8Q-2L4E8LaN*+m#vD`gRFTwrW*QU`o!s+W%c}Ghwu~tN8AoOFe6hW!ZdV#z7ZUG#_jQUwZ+>NY{w1^PJr6i#x7@F)IGlZuYpq2x?45KpdY~V&#2dZAlQi*LbMOvJkX|X#}hHWn<+*+6?z~}q60X_A$tWt(I5aSd#N7Y3kPTvMhTC6%YiY`#7M_32hU!w%{z}>)%|wXQ_g^N0p!G=Nv)5;G?PrpxLTqx*OYLma#3f}G1L~g4wD!Uncnw0PEXK}^G+xBmd40wN!L7$(dMQXWcZ~8VL^^Wwf*|j?dGwE-a_%7z;Je!JsWx+29gpVf*~X(9U6$ms|M%mM*!Q0w|HDemFDIS-djLGrSbo}e-{cEl?Q2#DP?tid?IZWCnirP6*T&d+r2LedNAKzOOe7cgQ6yW)Br+ErUamL#NZ4ykpr<KxaE@xn2o9sWOgIRvF>Z>V?ty9jUbNp6>sZ)op9c&A9JktKXn=+2dS1otWaHJP!N1Nyh2jXK7{(c;<X9$XO;;!x@-u&&29|*CAkAKeB(H6jNLapWmU-vs$djQ!b-nRM{!43<%bR*NUacx9L~Q%BDtzNve_AjB|ODWAI(j;Vk+)Q^JEZxGR@TxskS3GigU|*WwB@MwyuZjK#yu;^kc;5LE)lojNKOG3~C_46G99hR9c1mq5=t}Hm26jBeKYKiS}$Ix$~@R$JI1!Q!t+`Z>nEwJ-Lnk4dryG*%UT-n2ZfG$F)cVXs<!HmOQnPtWz0iZn_0e7H>$|BObMdrGMm0C-EtU)2S#Tjq8v?K(>6jA2}Tw)(~gK`XF^-ou+)+q&wZuf`V=WshZ~vXzDB*wo5eI0V=Rg!r-xn{7o~-usHAOM)F&o;Ft0NwMrkB!DFk~aV{%=xQhm&X|V3MGFzCcGN)QyGs#(`AEHa==bRp0{z37Fr=!%zGybCqU@4+oT@1Lv3t%D>VB9g5;u1wkx+W`aA8ydx@g51nS?lRVH#HQuejqOE3T^0V23lX4`*1(}iE;Ng-JfKINI|QKtCLlfW&PykK4vwyU6!INhL<<Ap2N5~G4F{tK-8%FZ_{1$#N!~j`Kt@p1jRnzV81Wd=?i^SUYQg&>KlDK)*Cs-cZ6!te@HzQ&(HGz&anmMjUn2P!TQvDd_u&1a0wtq4vw$FpHH|t*AQ?v^I%4=eKpHu4Tt-@#H&kaM9^a4g)zm>f`Uhw6wQPDXxGiuXiesQ%`wYyt{&K;z)i=w1BiME=6cH8R5z=}<#2nIp&s8Ylm{<IFEFtmnXiVS4p&?9BPGF~M(aZaKN0pOh`0{ycf8;$(FA_hb-1w-^cLDWO_{$}J`Qd0zpONO!GB)Wp66mu_zHo6G~FFouDCA3d>skzd!aE7`edRC6C3=^bKEgvLllPkR40Z<b3rIs!0Kb4kQ?k;C|hAQ{p4}Vnns2<>fqwg^xE`>0AX*2L~bF}UPr06HE@m(5<oWVT<bzm-JqB4ua5L9l(VW$n?ZBy2=05ZbzZ<_vH_ZU+}(4ZDs6#NqPi%g61Q!a#tGUORV{BilNGz}Np`;%L@2BDzv?`_5tkZoP@s2!!|r}>@Y&!zM#a}!72jrEdO)MiWOu=tObE6Ns{_MiYQPRUo{g@VVsA*mx+`PY!$av-UK~4a7SL8WEGkv^f_JP|aNz4hrRuLF<bpuIR3-te*%P>caYQuRY<$IWk{8NZo*rb_jXARChcmYw1$a}g5H#$=OMt$|66;;^2l?{#U21Z%zYUIafBB%4OmNYJZO&t?Qw4nR`Il=?S7`vFS+M0#$KvZv?(Lx23F6!KD>)`kBCX?B_6~nJnYTww2EL^NV1of!E~Bf>Ql5j2yzTZ4GJT^9CD+!?15d2b>QvAj>2wzeK?7y1miN*dewZO;Cs3a6DuzYCkk)79{bMI&'
    b'VtAey2_5Dn8x3<-;&mRV0@Uh)1v}1{qF9e_T`2E_rGdAX@BRQ*%-F9b4EO3&<LS=f4yC5XA-*Ac6oh4R>jadaH**GB9J5<FfyjIJ*C4Zz3)L2d#YTWqs0D<%eRfjmL33|{0HOReQT1X`G5M2N4HwUnI4-QDE!Ed$E^!~pIXR~JxL}Rqs46;u%|pIsuF=BOZ*jK<pM#~Rr_g`?!m4gG(XkXTyZB7#mJM?dFpQ6gp`V`h7gB?bKKAke>E9a{ZUTz%uY46pu_4}N*0)C=STtcn?4x5tjB#JUHyA*xxp5b`T^<AnN0u*i^O_bK{;0^19;5LLWXFGERRi-ygBT0qEtrzqN<ZB{MgMuz70Zt%ZlH*P&9@Ks{}s*I?q2<&&Y%JmFyY9w-N}?s77^7aRh{7&qF0l4B6tyrkCl2TC>SBhw)FvDZY_N9u4-X1Ty!X<R`<Grjk;V-%kC{*O3utg!R^o9a<(|8A!}$TJO6Rzsc25*aW7ibL&19Azw8&a+kTCEO+3&(uDCsFsmS*^h{7}Q&9UvbmgNLNO)lC-1`Jyr+pwrhKK(9Q=@XFBy>mxy>X%%bFM>GQ6-o}WP=LnU6Sjl5@lM+>_LJ@yYv%)P2dcxEe+OGSWsTLX+ekpouw>5#ThRPUFSV%?D5mJ_auD{l*fcBBhmi#=ISFJFH`u9})S}F)!vTbow+Lc4gwHii-4g3S{(m6EqEPcIAVhv#ghSqIHt4q!dMY~$u+EcXk~CLrz;CgWe;7RhROs6vhz}aU3xSGgzrWmmXxJ;r;#c2X#%Ldaa}{V*Xipe5Q`M5EWs%O3IZ&`_V>N}}X`UUy&The=Kx^DKnpXvM02kBoQe|p@$9Er*WmZIyn0E@p3DynzfFmm?=WAej4)Y5)npznK(Io%jGAp?WAz3Rl2PIr=v)A7b8VoGO(zw3?JU{GY&^f~{vo}*q+4wNe($5aluOU&2iPFX0zsO5cnj2bz_&gGKwSQtjjUIrOpz_0=sJhJB#2!prrRox@DVr=}F%q(Bv1zQ-z}`t_E^zh(7L%e%xDft9*6w66?FhW1Z^1D|l0fLuxDiXcJ4zST!T$&7QZWs`Y3gMO%cvePKbvr2srGUiwXQ(9$}X?z!4(jB0Bj!_d`ZVj>_{cxbr0EZ=W(3`AQHA_k&hUaELsftB!QE&fN7K?Itawl!V=iT9C_Z74D1}fnGYhUU6dr-{G2o!ES6)1n${{)XeomzP2(x48T?;4ntl#dg%~_*RaaAigP+Xi<k=nE_M-oNdT#?l)%ygjw1&q>8xtNDjl`a81}xE_+2#boh}EW1aYEnyC-!6qh^iTu?=6soUU^N>vt(}BA^DMQ0N*7$D^iNO2J}%SyKM*c-Za@bG{)m#1vL@%gIB9wE}e=^qK>L=DDpXZ64uo<qH72^NkJ8|`q&CZk6^xCq%GZk78i`Efy98Id-tDGh^B2N@+S23giSGmxX=H0=zI)2oOznF3|3;dRAdHjAmpADhQyz~WK=ADl-W?piqM5V7=^-zJ)+@pf0pc{`L^H!oPLJ833ZOc7MEP@?;Zz~rHILvojcd4Lvs!4?LblAHf7ej06M55O`e4D?by*UM39qLRJ4-pFWPPQ_e@`AA%1{h#k+`(Buty*s91|+Pn}uKv}Nexz>J6AGY^HLctF(kPL2c2Zn@zur&D+Z(2;KEAjlp+qX)q5>`3%F#5=rL2Om?4&(G@6&G1Oz%SQSYc)|b9eS<uAqjPBwgB>k%7dn5fPbRLxvErGheGsg)1J8z2)*|cA&8`}OkW>If@q)!UA$KHi;UWoU*z(DW%1~_jwPkcf2`%rIon)swyzFO+b|{6E_YwMPHk0ldM=dL64x-e^Fl+CDc^i1CA31dZLyb3pTt5yClMKBykruc{3FAtU6p;)iC!PT(`=5`m523W6OIGS}3gFV8cP*iEL;-q=g)y}>6cYTO2)o+wS`TH?+V;3z!Y-H&(_NvJuxL3h!j%?(%~;)FejPPt5W1@zp|B^in!$+13yek^2Lwu90$H+9zqjtg046;|+sG+~xR5SzV(v0dmQ60Gv3hCBCTgxG22LslDo!ok55{88GI8C-S5Z'
    b'4SEuYo#axjlY<mTy|`c=O#6TZZYmlgZa{T}a~R%)^(%MxEZlmWOtWoW=fFlgtl%}Z4w=R*Lrmeb(mlOQK#e7n4*;#bGt3(?v@pOAHQq-97jIu+zQq=gpxO~vt7s0(-dh}e1mJP20WMY+ORUcUt47RE373%K(OsT?+M*|`M-d$##NSQa!?6*dmr?-(6(D8d^sL|u8UKnWP$v)9R(W$_{V4bpNt(z90Me&M+1usf!n^xPJn#;Nx97T2B-C))#iF2`>t;Yd+QF6sd5a|`RNBe#<c*CQeUxL*r*Q%i1eGx}SF8su^IACh|wVxQ#j0|X}=iku1}t9h&Y%UV^1j=7ASLa<DFRQ=W%@jc^d9s_o)_nlc_qh&i(r&mBMWqMH>$XN1XVOQmEON!L&9l<-vR4i8(3p>vaoabW_1im8Vo{Bi(%TKeQKP#@E2g_t(QoQ?q;)_5lG(X@fqoz!@#I!JHcjznjwN<RcVX%MR*^ml(F2fGC=g#glw`@u$$Tta8H(^m!BnsJ%A*PiabC_9giXhG=x{HB^gFb;~|GhKmtp2RUrkW{XWF4X4!*lAO-srYem*gfGwrxx9;obd7T5hKcpKU|-C14OU9I!a)LnRzA!bB70Oph^}M`WT~4s|(0uYFJRDnq-vqS`R$?`z>nwyFsNUp=WQ4Q+!(ZbYYPhv!&ZLas8}aE@`DNl8NYIeE=`F{!IspNT$2#8HtCe(e0sKCD>5fgsa~YqmI;X!;<iiX!w<9p{ePLG2@~bAqm|7Aj8{oyJ~l-0|Chw58MU56#FJw4QeTS``u;Ed;-AP6aoaCT$ktJ7`YdnskKlPN{Rg@$l!K&_%dM%q3ND$FkPqig&v`sAtf8eF4MAA1+jF0f8XyI_G>7YPOkHmljn$v-GhonkE`sgaLS(Ue66k3l<8a`cb!$B)mqVGy{d_vpp)mYOj`_BbTu!LnsW)mkb2_^oxa4I&@kAvD;HK`cMgLzA7Mf)vN`0K8F^Fz*)jOOU|TU5yF5T$)~TpuxURn$H+^|k*;$bY!TE(npY8N{-^mY9u-&eytyNOGkA~S2u3uLNBpd>Gj_Zvu>Qh@gf$G;!^q!YtxN`|(9O7httE4Q6?uLghOhaM4SpSwGF^?0zZ_gO)t?{VEWQ>~p3PLxpJmeYBC@Ltlfr{s#!B5#-OCZn4~EjJfcIFQzLFI)cwah3{xw4zP8Vi}{8=9NO}YCvkYLvP$XviZKV6vYJIVUSIZE;NMR<+9oLaBCBzjo_Rj9nK54<_ak#(V^8}XQ;Yccv)gd1f_fy(irawZy2Q7b+I!4iH4HaahvtoF&KL_%F8e}N(<?ip&~xuVc2rRMA@e7KSCEUbmg1<ATdej00pE)zQf@SwN5EsFte;MwJbl+`hZ9sRia5Cid`C?af)Kq6A*aHhj8u;7xR9{-H*K1X7*#xgwbuMv#-7)y@dfhbPSf@3B1)(=lVI?kkxq;0%%QOrZfU}iq9G1+Zqj28wW)}c^yzww3<6xA>WWJ?hQ4w|QiJJvpBz`Q|iITWMHqgB#1IyF7jC!DFKE9Y?AJY|xhLqJewjQ}m`5@^8ty7&{$FpLoTwcG&RM@l6JrBQQ~>X=74?Tx6HSdNXzME>rH93QD*R}9ncV?ROcu@%i%Q~k=pHOi~d{`8%IipnRNk${Za8|e#p8bxyrBE1Z=njQWv%_QR&uVy&&3Xxph%RTR^_y`Q=ZN09*76xePmbW$IkIFdr|3?#cRe#X{fKJB=>bA(AL8T9Hl~+OwPVMmTbemQs+Oxw0udr#d?Yd`lN-pT|Ac|sP@E-pm7vlgr>$i+QMq{QOaX!H$%%E$b&Wf48t9T8be+NzKXw9{}lEmAR<oTzoLs>+O+CNo>bj%tOn;o(Ga!)}x+c4uh<PSr7hO12WGLX1&8#S0*rSa+|G(qee-8^O0;=?1%NW~cc1AxHu(8yN0>&x=$38BKb7b!qFyk3AORnS#NcMTf$$C@+UzJ8VL@S&%Mx@8!QF;jG_@ZQy%J$K=0BFBTLsm1_A%#W=4OUxNhG2*q=5FW9@<EQYXBwSi^22ka-{}*s(4L8a`PoLX-+_xCdmdLyiY<!aas'
    b'LJ~dLN(aH)R5J}=<-maZ4>&I9l1#CN+3{8ZKc?l3OBS#bk<RX!o0RMWIF<XD#i0eg3{@`sOI^$6({bw>$<_x1VQ1Bmj*-G3XWz*rLA-ti^+yh_d{JDr9=TT7KOgYnc&#nKn&xF+aaJ%-cic5fm@NZ-X<nJIDQ7C)f(ASkpwJ%D7IF^5!9hM13}{F&gjaAv*m(xP*o1u_)Cq|MJwi`io#SB-&j6L<T-t-X&(t{-3Cu_A}y%_g^DjIKIv8mH@fj6qgph|qm+G@Y8LS}OsAr=J*?~htr{PGzc&k33kno%wBNN82;E2Jb_mLD8+rLRyn9hF{{Pi)5n^TTxezKl!>3}1+yNKp2`hg2^RP<=y+nLI%Kd_!#`H-XJV2)70i%0zJ{&}Q-Xpl34yMi~(vsWab7c)1Q|1v-;}wnr4vRuU=i`f~b~aN__hBYr)fDEMi>Q$63Z8Z#UWLk-#3DuW+8w!pA(rdH2is+vP0m;ZY@FVw*d`+aDMYgjpGG)YS&*fmN3JUzdSIYNz)-F5nD{HEFo5<0bi-He9QgyY4XYNOA+J~A)Q-(6)&e62C|lUr9aWbOfhl|*?WZ-f2oU^1jr=+7xzAQhf=N&v6Z+@FOZ*AYlN%!CNb0~Pxa@(yo<S6e*aYR}b5Y&jfb4Tk^a#f3lI;6(HI`}SljW4UtG}!p#lzlyMlT?3v#!>r2_14nTibkell1;ldQz(W+xzMj6w9@^;<B0)X!|bcfj(@)8LsI7OXY<445psHtFyBj<V5x6zSG10q&HdAJ!7gcm9jJL8|KD@O~iBj5_HI8D|UX#lZ?YQQPdOT@0pOn!>z5<gNk&Nc2rg%3BJmnN+>-py`I09Vo;bsBo$BqARw|PJaoIwpHPNF*~SDIm+gd?Ev}w#N3E-<BJI43XAu#yp@aU2<Hz5DT#Wo02^>-zma%u*if-M>qEn9KwfPb^rI_i&ttwlh60VYiLljK$z%NjXv?{`b37k_v1D@Ag1AHYjQ)$@@mRq$_`ETtgR>7&u`Wa4yKQs*h!v08r9+u6+klpopQld~2q1-@hkZ|Ks>Fl6FE2XX}Lz;53=xVIij+ldG;C;e^|KTkv{!SdKYF}g94HF;w4t4L;I#pdz_#R$&WAdd~IyY5KlSrZI?AE%r&fH}7Dv2H!+c3+_IXUcnu>M~NZffWZ8P<U0@^fWXb+aWA0QfsO9XmGxZUM)%wDM{Lwf^-el$U0!%1W5*#tX;vb6gT#gk)9xjh|9|lIZ^aOCeaU*UJiE;qP5S@gTeNewl<pIln3H#l@)%$~Wdmk3b)BcTq9(V@*vLmwy=Nz9g6kop+3WDIN7KQCz!8))(&h4fr~0hHt&;*2LK@<zv+`5eam_TMVIOi7(nm-{cbk2|?82nky2&R<~m!8AwWA$@3My8X>O1se@c<p0|oq!uJeDkl~EnX`Adc@rgV)-%nY1eEdz0iOCYE#TcE4$*u<imo2&SO4Mdyke0`-%?4+{-s7sj4@VW#%iC4RajuKa^6>NbSP{S7^(w*F2Z<MUyFdfyVVcy%eYa#yKgW}U;N-`i_die?e@TbV_@3S9@i>2w|JZTU(FTdyC3IRw_^!j&IT$k*{Ee;T(C8Xi5hB}|8ROO%Kk}hcw^$r(TRPcfiz|td_^@`WEp6#m9w`L08U=<Dfhil0?_M_ouk-&l(T6`t2(w$L`Wqv8$^0)3(?HZTUawyfRU#0+4!%P8U{TEX*+xrdI6osu4IF0&PF{@#8E{hu{_u%Nw2+cN^iFJz4;6-Q#vN&=hz!BNN7#v`YBb@+eJK=R0)q~s*AwS2(-7u;E(I<^>iQs!t$R&!n+tRZ&ptAOS|<Rv_v5Gc+6{y=JE}KwOb1h7QiGQ$q>76+uLF3l7?1^Y!fQa|VSBjtSVoRGB*Zj_K}nB}*KL>>FhC5CI^pCC{6r+4w$^YgZ&eiM0HDdbu}KtEw(Hy1OsNt=nIkGX7oCXT8v4$ya2`U+%2hTejGJ=4X)2e{|AkkJg3&CF!EW`)Jt$8rg921J#ux4x%1?P4D0}*`aKfKp7|P7UVk-%_jl&5K_%z$cGD~X@S;u(LBuv}!plIfMi{2g6okSQ'
    b'jabIRcPfA9u7%I}a^A+nrV#R<@6=bSAIHra{VaniI^hPkt;-in+^JI|W?x8kZe9BJ<`d5Z5Sn!PFZYuns4~gf}6!I+dF}ffi<dzzId1sF;-lDTh-%=ZLhFEGE3}XS{14z@)uBSG_YS;No#q80RLAH}YamCsO?%}knY}D(BG=A*khXSCNiU>wT4@Ir686jPioXW~+>bFD?oR~C`S4Z+Z0U*;^ZfJ2DsMl-sGn5)GE(A|098XKTpsDL6VAZ^+AV=IM>E3ewR3TRl8&IG*z@mJSn{~kxNvzeep}=LQzQ|f2P_zu>f|5KgE;cug30eTQ_EW4=gtegkO}O9S0{Wf4wAw_n8><yqt_uXQEEv+j!lLZeK_9nd+l|UF@R$;rT*O-WYK4L#5I$E7Iu<h!`Xe~Q4kcW{s<RxF;ViDbeXF#REkh*`OGBU*FiZXg?Q-X{M$Y*>5mDwtzv4k;#7%;bdAMjuei1r3GZ(XkOw%}Z9MqKk4NbjubXr@_-+`Fw@T_ORxgvY;a3@E?`GWx4vFeR9Z@tlX4FM6Lx_&Oe?#?UGM&%=A0N)XH_Sw336lH_!$%oDJlm>x($@rSKm1~Ugxb=Kl$Eyox5|Ygj3qDx~*>>E&%O9A>bGP>|CV9n6KOkE{3f|<fJ1NGB8!$E1nqRt#9jYGTovI^Edx9eVr}ARUnXF7of&u3#p86l=Y>z;=vYpJzMd&_AEV*0kP92Buo{mC_`wRd)a%dRaGf?W)Ur%Ih$lCz??w%F=j0_^&cLx~$9h0rIf?kbjQP2gLdNbFRr7gH?NLfy;J{VA&*qZf05nIwOCx~xwR!eU(U$`DsBaJVuW|F%U2)9KN@u`4p_mYe=`1|Ap7KBl|?}nDith+Q=r|O%-@!&1j9vP5m-|X2)8!$fv`YW~lKJ7f&h|TBaKnam5Ez#b(iyUYwZxVUYBbBK@<FppbLBl!;1<<JK{}M<0Pymkla}t~g_j3aJ)^A!CHBPwC2wBo+m75QypFRZ})pyPGql3f{iEZ;~gg?ie^~_<Q4mKZ*z5v{d0`?1BIX{X?EszQ%?cEgdyuXSEFgnu1HUJVr$neEU{8g82&~wIo&UBz7=_goAo4BtGB?#r}=M$OU4L0zNrkZWY9dtOHi3n5kn%}|htU#xvslqA~0sk+Q{l^J@0^i17qjdxmk@zUOEfFI?uJUOc^`)q@pVkzc>?^WwNjyy_UV}LS9eco`kB@-7jek#)A9fBUH)vz0By6(ITQ?i)s-p`ZyvGWl;CQTG!(D~$qB?b04OS;Nu1r8MhzpnKFnfacr-`r{gwoGd=U-tS(zw#HqCENA3^tJN$i3HJ@pVgLTV)oN$vmNBB9lznyNPi3!<<OS(EHX8RNMz?)r`G*sd5wL7>onx{auSh8$E6vmWGNIR!;W3z;i~9+}f&pR^75qN%#N!h;Zbs5rs7Fe9VMl!H1~f{YD-vfp!xbBwk(?9)ROEeX37+kyBe%v(6cA<U6EFfulAzO75X~jy(oP3^M?eOqhZh3VzWeuT}6@rl-0Vy!pSo#xdQQ^tl3GV7<My_;B2==qC3-#hpQhgWBcbt_fAa+c1pdi<9zw9oTNe!mVTx_BXh+i1`fhux4*RBFIz_3o6YYppY{30Bm0cld-1Zo-~G^JL%+n`UH(B*QN>7d-}FcZ4G?Me%>bqYO)OA0odaQ!e-=2(r;MXrzzn~VXU`+x4s~DgpNGg*}{OBLZo+bw(jU@Cx~mSRg%W4$DY_r7e5kB(5Y8xb;;6=n!Z+NAAR1mlJcFgI3t(ODj{Ciawa{um>pXQJ=C@`IsC<0_Y}TlEaP+saDF0E26aPVMV6HQGLFlIa9I6+Tq=oErccTNMHSM@V(GJATzz^escQ3Le1wgbK1mviv$)wQ;Oc7M;A)qtS9Vm`)|%fsDNu~~4D0u*v<XBRX<#M%rx$FCMMpux!^}hIxxb3g#22oE>D_Ubg<G{zsns5kWUvEAM_DY*h#RM+-aB0X1Jm*v&9}{cTF?NP<%!27@#(<|XV|G$JVsnrk<suB8lF6b;@|@wM{pErff8m*$s~8PG)igNV5w>cal6m$py(LZ9vL`-<3SFCxP'
    b'UREOnLZde}#E{Z8vaVt3fEK1pRS)Y{;{Bo*v!n-5sqO8@1A)-3<-}-^=wpag9dXf5qxRZvawX8JHNstm*z#JqgpVg17=ztu*0uV&=Ws4J9&??9?+sy;ZtQv!EhAJr;SuAJjC~i*4}v863cZ>Om}b1Zzh7#S|gVII>Lw^yi5LVg2)IH^%Su&tz|9pp2aiJ7JrT*MlK+-BA;KiFONfBzf<)|EJ9QS1u?^TmdWNn!uyH2TiuJF=5WBQ?YyC80GHNRj>u2KgKzd>PPT6kx7Xp_pJd}8}kaL*>HrqU7nt|p`gO*Yqww%-64TQ3Tz1|IC&Bm?aCe>k?E2O#1GZH<+~s<7}aJiQ3bF!EJ>Gpa;}G^E@CC~w9AWMz^h8m_2|fgb4i96PBwd)!3i6P9#!yNI1deJ{%=L8_ql9=yoL+O`R>^pZ~km0`R&&%N&Vsl#Cp<d_G)J`qg5kN9l5T9x}y;i&0l!xe89hr_zIyHts837-y$~~tz|MoT>>arO+X_A`wF8~F&TM#+yryGQeG5}(ms7T>HIKD)NHAEh+d461HS#u2EB;Qq6bn5+>zbgCi86-P+HE(kt;5#q2WfNx==p)0BQuSQhy!JdWGZOTxH_RlsUIbZ@AVrRo?=!YaIY$y1#tLPD=Y%L3Mr#MRoUT^fjG1{+y?Cu4N$q931edAPUpJ=rgF&RL&C7mGuivlNDGz+#svqmtmY&JFbBP3-iLF6(~H*wq%TjCVm&^kxcEKa~e9rFag#@$NI&cF5MiVEHE8fZ--|-rOMlquGk1&|FB!jVl0cbz{%@*W#rI8p_Q3YC}fsf`i)Zzz`$p@;P*fLXLKQ=GLc|e+mDo_fJf;v`7u?bEf7aYe3_qZIA_bb@up{S-i=iU_hfdFlcXEUPz^mo9_@isy=iswNTvL>wmsg<dQ1d6^ry3I0dUL1L!yr$YXyaqJI}HULsahEcsJcpzNXwIq<i`~HjBMXO1d^~*cop^@dhd#tk*(W+JznBl%&^r?#3p$l-}#N|MsN89-Uk?VQIB>7La92S-;*H5N;K)X@toIZRNR$r3ID?s(r}tirC+^*@LE>QQk>r^c<qk6lkAlNtumO7|(H@@~1k(YLdwpMoUw<>2S7y>TOyuD}Bj~j!1jNP4$RynRk$KaKX!n&+|ys!jHa6^KmVfT4+x?bT4g20_D5oF+RE}2Kq8#cPKs4GVY0wP{^v#Ewe`Ne+;?V<Rkkgi1!Bn7nZU|uyDdAg$^&-3vk<C6I__ECk+}r7gtKG1}mcW+bpwMHQ`@OoA4Dun^aCqY;5wqUo2fYuG55!)|fK3kKchU6LFp;Z{O)e&u)LRm3+)w7IXsmv(m$>np;oCf3=I#E^=N#1gch=k$|uXn$g0ohF?W;7QgXOUEt}v0y3bdEt3B5(L(M~fOXqSG=GQhx>aCk{vVJ+j^X66_H};=WrWy0bVZ5ehee{ZCPf*HeYs+U@fzZln&!T$0=Dqk-#R+%Xhdi(t$gET2YIhzvTCDXwXQ>huea5H3KTIQKut55(H2TgIg@h^1VwN1Qqot`HQZ8x?VQK&>X=9+g7vzbCO7?ksl8p|fQRn*&J~C9pG;9iY<_TwGVDn!iia(8#opBfo1k4{G7|MkC`kxaSC$`eQ`azOOqK+lsw*cZkQ0ODAqm9A1gS^K+0?1M0dWYJf++CC@6vdwH7p|BBN7B_(uZ^QZCC0?wV67)&Fz8oRBG^wcX0LSJoCYFimszm((l!yH-R3=u(L)-zvqZA-`2gGz(A0eSvv=sMOVK{)ZJyNM%i1#mmJNd@7WHYJ4$N=dQ5p@adRA^K(<fU#6Psyd?$2FUOUw~-x##rhn;|Oa}EoB+*RZ?5YM#mpbcfb$C771I5l$+FJX>B%nTMCal`6ryv~$WWi~{ERNe});P+3xq$ryG(2GwB@CQKtK88n`><2Dv=Gt02|EfYEp0X}sXcO~Y_Ok4MW6fYkj;MJHi2M7ZHZ7By*5hPirqVf-gy<>*xVe)TGDqUEE+3&vGbdVDGS#hROOoowjhKZF9s?AuRtHCUp|Ti3^udj2f}V2F$!=uG%D-SCtmdSyjrmES<c4&<3TVe4'
    b'KEVrkocEW*x#RTN?aY1YLeytQ28ZqAx14|`gcYY&f<oL_EMZ`Kj~b&wc2{;9?5MV^oxXk@2=8XTkXl_wNI;ljty(@}1>x!_@ULfdWc9O2U>TAa`Dc!-<OTw36@Es9A%|WL?3>1E?PC8>F!WuDyT=SqddcM2wa@*}0ukGuuUyh{VcOtBIO6AxKs0~Qw<wTrsPK?ZhQWxOVE1ImT3VQEj1E2%MS)2KGcLQ@y(?mB?U<df%g6&4@&YCTK=k&8`GhIwI?+b%FriB^V>v;31+%i)Lp(WdSA=f$fu0ppN4vPM_eDOYGAcYY%wG%a9T$#dF)XYOy&daN$BTTo#5rE6C#xvYBbt^X9ESSITD^1_4i!5ef|69NNab`8X<x<swOj+erlIa8T<7@U3Au}OLuqd<=%<OnL}PT03RO*#zD9jkEk+re<62c3h%`uQ*JP%ArNI)eD3T4x_38Lad=M4*JrC}{AuXx5chRT%e0mk|0n^X~ETaepoENGYM#LI>BdON`5*;*4pEjiV^v_{;-Gar6xRa1YEZFt;!IS0QA0ik@mtE-V7CRSE4b)$4ZM#ft>sZZ${u(;Fk2)Nivix|PoHwy_a$$P$W&rPn>_ImC6}YBa1+C31O7bmM%n)Wt0B3(&`t+s}i}rDC7|xjMz0i5avZ04N)elFXM_vsivykrU{+>yEAIgN`RIdab)PpRQFnUziWQ#OF(D>Zfh&n%d7Q{CZp=^D)kOwsGQZkDFc=fs?A;PR-IxFUHAL(78#4UfJzvE78wGOpgyL4uLK&dm?v5F!BNnX$Aa{EG`B_LIuT=zFJp@%W8VE<AI<8KlkOWBGRV4qhmw%N6|Gn=imYYMtlRTCDnUE3X(cZxIUxx~`z9`G{TrR1M%^kun;4Z37<q8?yM2_?{u)wzvG`4;j@TExCSAk$*+QCN1Oni*OpCQi6y`k6_i?wELF<mFlr42=7Qt`G2fs=u#435KEJY|=k9Avq))jZ)7NLsa`Xf5bsI@nk(KE{{i|C4$i|0w#r{tes-i+Jr}J<Os37@u)RRm0`u;xp%CXDVnHx(W}Cz3%_nha30k#1w14YoR-*B4D2N|t^1p@{t!clhh==>1!N^w_MZ)5`oH-hr89PKXz(Mnz$P|?#c-Ct9B?tU5Bq#unsue%*l%2)HgMn4;X|Tnjbm8LQIPyHoa^Wt2nw3)f#b%&P<{@f!zhAPu^pXfB3$uiQ~f$2@ZZ#Hxsq65v4-E6xmNh@ZWVIK32DgAG&XE|`e~gBlWH#dC#6DEif=R_bDgfe{cKZs7-_|GuR;~7%D!KHI?OsMwJ%o8B`+!g4SeQhOu*XTZ`a?YbML;rl1MY8_M7CSdIdwzv66OBv<XKsHjiREuzV7>x2o}{nKK+=%x7YmXDNFW)WO6B(r$6kCcYUU$8D(ZCk&<@-Jw7iv1Zn4d%~kE--vs|7bh=gQ9Eb=Dbmq<rhhLn-PSnd*#uIyauG+q-z#f%j5hDmL`1__)Dv(yI#+ju8@tw0>3-p6!>>Y*oUyn)LfaDbwKY$<bYx~{gz1=i+VRn>ZE8Q)MUa2J$fK;NvMc#j`GrDgN8L5v?VDw#fAaz$X5_S+a2P$HwMkw~%EX}-o$|(e1swhh#cURS^Z6o>X45zJ*bAp&Nj`T(T}5rD;dKgNJzt8C?Zbh-O$lBgW!6nBZpl^w%BB2+p|5a$C+|cNUN1NZ7J<Rj3J-bB)UkG)%oNSD$a*8m@o%Ka8<o*D6hRGRAzw<3LW>)Ow2KuR>2h>iuqwOejwrdrh16q|1ft+!YHwDsRI<b*cAl`|INRCBj@{!vi(44y+D_ptw<I5n54u~A1*oXlLRKyAx8FlQYd`CLsX>UP44;S~BG7AeV{n`x@>x5hl>;<Q5O+SLe>mzu5Gopd%yE!7A&|4yFMz_V0ROy?d?t+;wP`yp+wuMQZ2Af3x91t-K*ACSz#`27U6!JS?)gED>H{?WTAy2-MKqX(jK~e6AlA&A|GyG?pm+>l8A)WKGs3LxSK23B<mi<pJ_dpS$I<OCa&X@V{=~EpM1Jyi%|nGnR(0(4CT&_VQ>5vF%?_K{DgwFi%g1ncM3zOI{t#'
    b'9?7JHz)a%iybxc*fEgZ3rd$PCoZ4T{*WJ291!`)6?Oq!MnvM#vMAOc_LaS4H+Pw<?(vdui6`D8_b~Q<)6B2>hnBkGax4Cz=*M_E2SrY#=UUYC=)GkF8s^PiD?gN?Zj5A%Re&sr$7%t(_@E_Pj|YeeLRdj8+3Dpn4HdJ$CF41R6cEfLFx#?|62YJ?hskfR0yTH0Gxj#>_ZCGPlsehXz7bwGzE-2NS{TdXp%s#+0CL{{x5*nK}bNLq|~Y`X$IGsx^d|MjBF#y`53ouYyjrA1tnzS`5(nJ&%qB;%CF1<JjR04&FjwE^S|+oWXsnb+sb|u@Evf`$L#|{9GAK(dt#}lQ_fAj&XgHOnv_cI$Qwni;|y=LpfY195)p!T?O2z`21FqZi-)oqNzk=gwfu0QY`v0Rz~%f+gSwtEPH;hiER0iN%NGD)P{yPlmesV?@-ld#tRv-9*ir97&<9UCRef^w-uDZR#Mu#Xrpl0trQKM?-05ae5<rlfTjOH+Cn>p@c4oTA9*>-0(nTr+RIce9edCpsdV%?E<S#*_KJ70<p>ulzSYP_I*ssiC>mWo&a2E#3IcJOd6NCO?KJAo&SHwXaY3Q^LukQ(zrKqu0%-@nsrf;h7o01lp%aY(ktRz$kxoNa5uTL@pq3xS2LfFlJnV!Veeg`f+tr1yJ#%`EMiX-n1{fG8z_&d?P9{&Gdd36)2o*wRH5K)RMLuZ>lM^@Tf7kKI_kLb_`Oet7p{zGf)-OdABTvay{gf)Sv4R71%NDb4UNsiDjfB`DN3%cveJuqzIHBmPZR=xcPIeQBgY)wRBDakbGeEeYXp|I_=67;&S2U*uQ6g6%x|bN6^1mqXn4*1APOp}NQ5-gQ{kfZ{W=r1HgJfiOy~IrWU1+M(fb>zS{J(4A8>|z<&1h^`lmHr4h0oKb=F^3pVo?-r=ynXIT6m<szBuJ}KkR%8e(LLy(JSV-^aQ8yaeVcl%IX?;S|h%5y<1?JMVA=OV?{>Y-d%J(ZS(4BFZ5hZ%mVJzcFY|zEb&MQ*gmgQN|Gc&K8{fc^%p~F>sW&zJYrp$lJ(e&Sa`r6L+Eqbhal402x4Ep62)UF6!f4>txCmq2-&uJ#q$6=FQQ6OsD;L$wvRl+thH)kH7114!JFA?mkva4M(6H2NkI*b-E!4U4;Cv9!pvk<s%-(H^Hty>)#P41$f0Y<uAH4sp@jj(@3hcrT<IAgE-`g8rpSGqB!@8KIZ}tSWtUe73atVjBmU97Ji6^++f?U@aF9g8ln<6U#UqK|MhIfik&o$=x;zvP==I704x;v@rN>ffvVDm_nyd7`+U8?n1|uw*AUGb(9=*~FX0XiZJ3JZ+08NYq5$hy|FfGPTW!ZAHb2PJ#=OZmCdnRk2=g1HKh1UKkIDzAjD=tc5dgfGtrt$%;iUAtyq1Qk1V;SHdkpyHPfnao9tB0XTZ~F&AXo}E|{^f<pb^MrB4~2jZWiNhIcO5kSf04E^bm=CO)O~t{F||OSdUeGxqv-$)Z&WS!tY7!xxCxD4?lL-iY2o7m8W&_<WH{LtuTMeNOC&Vh@kc+I_25V?GYH(&=@blm6zSJeC;cHPKo1fneM=8H*4@7+OH$5thtMe*qwyv|$W@mgePfpQJPn`kQhsr`j1`s<T0@%Y91NwZW($~ey$e)E!`}4Z@jr<>gvx4SMVl1LLr7DPI3}9aaNOaf!@A4PGqHr8LbH-ibktS}IcJ8p`G`@{Y>PlAL&jVBf67Veo<-g|{84@R3TdtSJnZwlC#4vLM}1Wd3aX0fcqashv>vA2XCb86V6hqAe~4#r89EvPHMRU=-sYB7+e5WHh_$OkQCg}I<!|?j)I6euxl(}mpg8y$5xBLVUV!1p3JjG<{r0PyTN(10=3je6GiqK1FOI=~2Z{Ta7cL}vf??}$tU=$PLI#&#zgQ+HKkTiBs1lqW#IjTcOra=5g>o<v<GGcB;x4WwE$A)XJZJ!$m)<%=6n*9F*J&3W)eL==f#2uV-oB8AE`o)%P2TRnD3Qa!2_xB_J5EcjQ4C6sk3hQn-RM$XZWOkz@=~MbGc9zpi>zI#Vt62O7@%RX;^yA;cRSSJw'
    b'iH}fEk21aQRKDkswO=dw(`R6&_bz$Z~ERh=GJ$Dl;I|V22$N<$7EpYmDO3CC))ifGY(bMbZV1S2XUNe#;6Y7*d?1p(oa)2ngL;+H%a%BEY}h#WEn^EA&20wCX-xAB{W}f@sqg-3N~C=uc>d9IqGVy;ZYXKK*<(w1je+YrO51Jw`Lv=@rsl)n&mst0oU~UpFU$uD6J{IAjwU`b%~K!u_XtdzZFTBC)-&(nqe7~e>R}u1f_{vkrN;XVq~ME+|L*h-M#i_G-b`nfvk83{y1Q)x@*TL;UU7N|Mcz~Suebr<bPJur|&wj1ps?YYfm4HcMgp)L9k0ySH8lZ55-nY^IV-ZPb9vk^^lAzUhYtexI}4mQ(`{fGrOUc9$}U7iK2Qqok(0_4<3tr)^)}0)68xmqHK55K*fcnq(Rnm4N9Br4@rUMBtw(Up5q8YF0SxlbW<yULfd#nm&{!g0K$Y!;53TmfiLeE+U#t^1$_!(nS?}<);3j0_V`eefNk0@u_Ez`Q>o>8WOJ)d6zSUOYxn)rqH_%$;BQ$aWTgDBO5iBb)aI6lRVpGmDq%ua+O!Z(HGZ!T%t3blh7)!P_~VB1b?i!);s6u;wn*EqK)JM_J=h5@Hue}H2|1q0iLgGyZc=rD9LvNR)+dOAmvhrow}Iz`r~edc3tA*O%oVQ=*DzTG&}Tt;?SgV#vZ$WjQbcqlgU*OdZ09MrDNDfFQ$20c444VWxkj1zAKJss(PWs&?DuXsK!H4eH3gnW8SiO$@+#jw)HSu4A;d+`{Efk*9j14(oq9mM#Giu~3!BSZb0eQQm#Y4If;d)k|2cuX3qnDjTR{EN&wC%S+qZ+BppWdFNq=G_v`7XsZUo&1)u=8B3oWBNPi%SUxZ?cu0nQw$G*DTcjjk$xDPy&7Y#IpHaT>{$8YECenr^ztk6@l0a@AYiP)|&k2}ZilMc6!h#)VL`&(x4dT8bZH>Mp`r2Us6j_&LBNe_(@5%0cRxlfBpY67MMl*9W{ve4rV<lU%yEdLv@%)rfJK1up~B@tDwFM(S#!>CRpdpAT`0zs}r>NPAbm2(^Md>2z?mqba+LlXdmYi$JO;a`>VyBQ&Voz|7){{N=FE80rzj%-^@KpnJavy+HOSa7Qyr+hA=A<2Y8+<fB#JM#2Vn&>#UsR%%=v(T~ubO5^T-W1Tql(^eIwE3ggof`B|GHXzUx=UhOoDUour*;Pf1-&(2>g^dAjTKFpZ3Ij8Xzve|na+|mk+_{bRz+G{Byf9LRFtR6QKMfJGc|o*R6L*n8!GI6N!k?-j-u&nsww@;c(F!-Ua)~g4QwL~KT5@D$A4FggDGeAlU&0iWsiFjAYhUHA7QzKS6uaapuv+B5`uEMwcc<c3ez6Ow$d>ki=F!63#PW;bwV3$p(eob{0BR8oqPOtDH5c^h6ZxzeB&CGcBoJ^h&#QHtNOeVE@d*K`?b*tXz;2ocyn)<GgzvX%g~HGYhuta=bRhooIuFLUE2jLMzBTBV)@Cd~fLSH{GdP)8y1J<pphXnrHKBUDfiOYCAq&}!M2zZ9Lq#d&zKp-x9pnC$&bO?*C5iezG|sQ!-ey76G;_?Vf<%EpW8<Kyo)PRx+z9RW_1u}nx!c*J0DV5dn}jz~-$Nc4vfbQ&x4nUQk{h+iR}DRu9!1<zWT(ihMJqS%F7q57)hoJA2@_q6vIXgLe=bv8K-!%%xV8;iSm-CLqOuI4$sXSBS|NBW7VlxV5DbPyv+lj_;}?2Ba)WqOCGz`^I=A|SndRd%AMFw61S`4-?(_S+V_bqSH)$B$?&PTi6C5)zd~mz3XT^p@MAx8(&0a}LUxnM{UJ4+MqFqbf_K2I3Wl)B)TZtWcXBDw`yiZp7!|A%#z$PFqQ*vyjqcV26QAFWSaiWEsB5=1`Z63fvdcZ1Hutbf0O~2Nj{8rHnH(#-uQibTDT)x4_RONL*R=twOl_F0I6A8R;*cP`brZmph8TS%waw5RvTvtvAWP}|77=wF>%bnzzo%kdo0<_f;n#mi;#*;U7Ty7a%9>YMU$pRE~F2tu3h5GmHAED$m#VvGP@lG@~fb*9m#v1S`+C->qJ<$=;E&i~'
    b'Xd^(+Tzy5_ln*49>%06zPg;rjv=rKBTZAQevM@DM(Wn@jHycVw4*bGa|<Hir5SCSj>?C?g`PCviCoR!Tn+jS3KnvNA5y9Qx3e;~I39(RkpPyz;)p+J+S&(`b|i4rB6r)lhbSbsXd&Oauj!;N?wKqoz!nzbJx=8aO#BetvU(S%jG-oQkzKLs5iW9i9K?~RS`13ren%*Nq)EDdT-EKu&<45}j06Wsf$=idQAJGva6<!aby8tV?ExVer-@!QapB`fUL-FtWKp178M9`fcms!qXhm_h%^C=`@vRSfMnrf)3eKL*EC?47fQioZYJ^Zc1(LyXpD9Ve}{jN+|q=GGgnQ^Jy7tZ+7P&P^)!R$?)+*shFyM6d`bTBT7bkDP8^XASs)12SHA6$)R56Lml}hs$((m8R~I?oL=M<>%a(7B8+UJX4Yu4ud>Dy~QW&eizc(?oW+IMK))PLhFkZ5eA?|HV6QJ8YFcWeEI1(O4Io+YG!fua4rj1<7fmpKE<W&f=SWy{^DrBb^HDRa)U+H9BiO0O0RC9Pr;QI!jOxevvhgshJlca#yJou5<vU^w-7Uu<Ye#%o%q+yf&yB1&746=hle9+C8;3;{(*37ejs>e>MPz0!`r<X+V(-sk<!vK5nI~VTwB_llQgRx6ST&KhfS;gSnkzhLleY)(-)P`Bg7kV5nb3A6K*wVmb0linucNZFpdFg7x*rLr5)BZa`rwQ$MZRhJ18))tGnzw%av|%v6L_TOa%+hTr$jLSkt3NCf)5erKJiH8sNL7nlU3PE$FE;{^|H6X{tI)Dx08z<2^r_^CNacmQpCK;DPuTVFONvDf$|%<`$MvA2{$Yi;J#4C3->fdY`3B>EJWvg;TAvQ8CXDk9Y54E71&-)Iq-g;!A0TKM~YwxlyHoWbFHYMHwj(K$cO%Vyif?<K#qNz0bm+<;EY2dj+$e21t+bE0{lsR$sy8_TYl>_KB4oLCl|C8Rw`@nkHf~nY(JUp&TUU9tT{e_fXsIw*OqWy*r!n)@DRi&|-VF+7*e9GCYV?3hr_Mu0QkH)Q`k>+sd3A?DX0vphhr~S8d4e3f7L?H60K)%7s+HtbZmM4N@IGt#5M6pvz?zh!K1dQw?O4V*XQJ?q+-KQZP3x#s|Qm)lhMcjVt0RIhkmt)j^Z5erjYM`Rk((ka?x#Oc-_&7n?E^zkXg^EGuCl{RWMbhJi}b<r&&j*byg99kg_SEq^A;IT>h;$F6ldcZiN5ANQi_b**^iyyzvs^1=49a6%2VeuoAEbLq8ovq3*Zf!i|t%5VF1X7<?N3(;~wz3M0fedDYk({8CJKDw?$DY+vde-r<c^M`iJsJ~w~8?)wgD1El#%BB^T;*@it`SL#jnaAP>Md$NCLG>XQi=E;xQA*!cB7W-2qD%IUV^~`KCj~6YB9`g^Ti*N)M+H-clI*wJyA0xDn8OXO5kG>|pof-wGya=Rm)M0Z0a6YZ{r-J>rC`&0{P;5U4>sJe_`wYx`oV0Ieje2rnGnl1#0x$mU92!c+0!TZYP2RV(8ZhVW&cQ{P`Yly!j>r}`1S+)0IZTy6P4CzU!pkDUoBtF<VEtau$!ipw5a>k2C6e=8+{i9+G?%iT^%Xe#U);-P;J$h^U;5a7eU*Em21KU4}Q}`)Oj?xPTZxZVS@vETNFXB3neb8Wn(<RK$Lv)ABi8?Cao$3%PNNsG&6SWc3+b&Q}p6H#yfPH`>5uq-v8p1e0^IT{lf}a9wT>JP9!HSKR7EG-9VSmdPwlHh9}4;sZ}1$;G==La+#Y=vlvAwn$rS#-~lK}svlGZ5qoI{YrIVO$SGT+j@CNG!eu3g-1<KwWo)BS$BNf7HYr1a3|0;D)$ILqPg~U<B~lNtt~8;WHVGvR1_!59*WlPmQSVp1#Ci6YrjmMMitT~|RGP|p996=3JFvyLe1cmEO6u+pha6)9;a$jE(lWfT8;jIfsBR8HPTZiE4M%{0&@-^r9nHchiCLWpCQG65v&b|ZcI;2f!Rzu9-i;$EmbaIf%SM;puE|H8b}0E5Lk1@t%DP8yK#Mh$P*)ZHuyPt1ErdMEhA7W~#?#Zb^hi=kF_c9Bmn'
    b'x+))3;u3v=BgW=PH2(46cQRqzk?bGf_mrqk{*d?O-mJDv5u~c@NOBYb<ki2;>NWdsZ^UaCRg#dcCvc`HvW+HI*N6vL_TuG;*fESH6iyO)Y68j()lp1?4cXyDbp$tCGmQme=@R=1pJTrW$&(O!h+uY>Z|E?Yo2-Z%~#tj#-oIb{~4%1H6Jv>$!14>`uFm?d`4VLVwGG{}Cmi8hG2Xvi~)_Jh;Sj_gds+c~X<%+UjD7fCDMF-%L<?OmGraLT5nuK)0uJ*fTE_Q%#u}`3O<Vx%hZabjX_GP+LbpHSJapV^f(Fg-BnfrCy&K@CXq)2-{eiUrIl#QI6t;L!v`?bd>dJW-m<+<XmTo)3GlsjOv#yQfT3!!H4?DmUod8SJ)bf&zlnhnDtw6!BH^;IeJVTwf!)(l6D0>enyspDg8<`D+*H7CO2>`EX>gqqemxJY@`u6+1ijRns*N`T9Oe(5)pMuK+NuEFj5$x+-3JFt71%13UC+lEBl?(UtItJUF&T5_~kB;i7XJM5*c>#$4G2|;(SFNGDHdK0PE&ou=tdaSCf`h?D}*`fhz}Hb<}14_!k60OR5DkPl$V*@O7X_yodLOMZ2+dsCa|_D!;IEPm{<f+Fb6e(15583n1Ir^)hM+U@W4GPOt=WIX#zIWfexZ%;S@&trX6x#ie*i+wkLyOD*NF(p^6$iwA9=GBc(dQV2N|&a!|)lNywnJd!Ak7;BHB^HtJBy!<g)%05Tu;Y=Nqd{Fh>w%se=GK`O^o@}3Iu&x534{;xt$`0I9DL4nEjqoSnbkx96#zQ1?ODHi_^9Q@PlO<j_n{ZJZSCc#QP>f|l_7l*Hv?4;i=$@@@<2I1-wx=&YiSlVg|G{|PRg-fHN*Nn#TaY<@%fR+s1wLMS45!o@3(J_jG6m)ZTtgS)!UHImtZDtvqU|XY&cHUzaK-Sn{$TzWvQ1$R{<;D>c|f1<V*rYY4*)`Dy{q(d7p3;G9aM@epC47%nhw?!c%NWWPu-1GKof=l^AV?c+2eEeEX_IFlAZ8<U+0@^lkHyNbP7u<D)`294V4g!%=%kWG^)X`LC_KcxdO{JyYz2At?a{LHXl^!#kY0&d_lyj{=Oa|D<5SPl(IcM41B{(imvWBe&0GpM++6TnG<<0@QdJ_q9Q##D}d$9(7+X*i`N}6^Y1S@ZyTjzFY%H1AsLR`N1Aa+4oqcwAUQ3=Ij_qKS{<x-lP<mxC4Gj#BQD^sBlrYY<U&w$7KJ%*!qZ<X5(99edQr03D%SHm8>tehrm3(dm`-&t7hP|OzAmIxZw0NdS}=$n)U|1u5U77%h8)2*qj{Rme}4E!1!7cA(KAradf;jh-OF8Om-4lR&{_n1&&H;Ejt7a4jUX{CI4Z<*SIlOevWWB2DQmavoN{S-#TNUmUip$ifCrQ#81I~W<MFPa5ooC)7}JA<iAmq-_irb8!IG4eKX9zf$NE!&{zRI;NWRcUO<zGl!+uYlxMWL>9<O9=DWnLFK%DSVC(Xaz1ho}rnV?q8qm?@Xz@+Y#Q>oiRQ7-+O%6D%3#{7h-Ul4=RiURkK#EV`SzppFE1%Su0%`g}q0JQy9xRp3}5%K{s3y4uuepL^nI(ui7R(!`UVv*e~T-U_V6UP(6=MUGOeoC+!_DcOAc0gBF(QLP#Rj+`lfZ-ld`@4%b71+gTMRPxHU`#kIBQ{u?dSS`NkK%Ya9&`xoCVY|~I`ybYt|W|BlePn77a*0=XH;t_A)XS7%P#qlztWXLe@8G8)pvDu65N6VM}Uh>Tp`?&LQBlJ{?vvR+~;dj>2RX|p5U|uDj*5Oezwxw9;q^P@%uv$`tx5%68fr#2c~;n!Z0IGU|U?pdZ1@?_F~MzBIJT=A*`i-@RNFaMgp()ZBy98IN+$n(DX@%AZagD9g+}WEI9_1jA}aY-+kuM$zZv=o;S&RaJpQDxh0}D(3KXOOYH{gYwh4H=lBMzj^z?yQ-4kO;=8foOmhSow|wTYA~s~D1f#aV@S5MCOtaNg%z!q7Gnj{HU~#kBm`B+-Fl0aQN?mJu0a!4_qOa5hR@q@_u>4U)8w4cG7{b*bSLCALbUYq{!f{`scBty8'
    b'Ul~l7KfXkej4El#U^f*Dnog-;!+-ak%f@BPrvO3geE|YY-=jmjt*Z||zp4;Bp?I_p_=lZ&q<YX4P3=#$16I!)7>zKM$kdd6ASs2!3;@A1LdYuK`HS`Nq80A^1`*H>_TizC+Y<z?6ZJz13JB8tl<h?$vD&n@Xz+&{@w9L+(V;b%qYl4(lpx4(7`IaA$eldWWnm$*HuOROV7x9@$P%L$hw~}^cPp$eTxl}o)5p%yK(6FOTP{B}vJ2Rp0&j#07vj?0D~jp@34DSUv!d15O;8|Mt|1s;>54xV9U#P(z<~=^jDyP`*`ohnZe54~<BOT<(T2~SAqe`-X<cGlrbW&%1;~in+CKcT-_3$vJL^D72`o%?m~&B5M2|m>8elL6=8CQGmmE|sB^}o^2L~!nIwYtcTO?}>l94G)x?UcLJgp7^rO1K??(g4DeK^6sMc6r{1d`+5Kbm*f%jt;j@6~QPhqiTOhZ&rSgjGbcn%zn&`yjYeFfUbmo=gwqHzUFbkWg4U7DJ*!xBN;u09(I^(Da@;%H}P-quWW-W=K#x<lf2M{ru-}SkzFLsx?HsBMCO?7^7vtZj-D*uWmfhv*sf`p0rCU!KVI1SQjA>27+gs+zM*+0ph?%gS|<83P278s{s7l^_h+Nvq2aybSGr||FwTavvgkfZ*$o@7L5)Awb{65!|$=Oo@9=Lqi>9dKkr$n<(NdjBW8>_LrWFG7LwXpk}PjWMbmFLXp`EzR^~Rmtya>@mV1+=ojji<9QxmC{`T?#-1KcwkCU6TxNe?<tuBN?@U}=xQ!`I+nKPsHQe1<s0ou}b{ArO&<uSTo_WB*8R%%>T%}1%>yqqwZzF?hSpV;j*F`M7hJ3Ydus821uS}h^)N5Dn+%2rFzvm2Uh3}G&ip^#UW|D`Zp0cpA4TyX<Df235xU^zds-2!)FQ0je(KwLCy=O+Mzv~$YFOA*`pWKNxg_T)j@MQ0)9MEVedWf;%sU$UUes=;nQD{9TiU8Ep{xY3Ce8JV4aBr<C93_~5Y)jew5&Oz-2+2H&q+T79aLVhli%5$*fdjLLB_Xi}or|69T+)IR@<x8zarA11~A2+gLrAhwP&HRO>lKt=7U$ez^@t^-VSGQKqeX;ujUh2;bNSe_{Z(mOm>oJ2TLdim&f@qVix}L+6V2}>er{Aoj)j`^I=mhHhKG;vL-s9T|njsv;QLt?6LllY^;r4bc^ECX_Ld2M+QnlExyh*nsja0NisGSm0$#ikUefN7<>$NpjmfQ2pV5f0L|5o)fFe2}CeE(UHH?~kSB0}sD*>k|$$b(&Qadm3N<_HD)WJ^`!0v2FL9#3a1-U@l*@%B?Y=urc`tL={#r$1PWF=9xUzfp`)!2k$5RfvjiNazVBIgDosIfx*@8{RB)A><gRjt+zWs_T$F;reAV`sXS2-+1F$<Nisf8_S@HwZ`lv)Y6#FdWOYx$<&<1XFjS$B*!T~ne;IymLw@T*$*qciKpf+I#qvaCC3{!&|+}S3GM|aOv;%iu)tdY^E#cF`mbJDNn#f(*6R~Nm$uCG{BPKh+t;P6^RCsHJkxO>ZaQa}5-&4nXJQ}{;RPWpk`V5!9+TjZr+`6JGCGFw4a76RwDqCu!k7g?v>9w~vH^kuNupoF#Zt-C*OK#v#KBQn%1#N6MMG{8WFaL=&fw3#-+^|drf@$oF|(Q$;55XDrZ0;h+n#J@a{B%ioL!9CHQ+XWWk<g9`{}+|Tb5foKGTpN`l#*-<rpE*4~8e$ct15txS-`$$Zjc80rQcg@#PV_D^-ardT)|~4l1TE|8FdXi&AhzOh+@Rj_^#N@fYlAQ*_+r5OlveG&sdHjFMoqVU%mdESle-ASpm}m(9RDK|&*~-Awm<4d6jf$UdOmjc3y-#Rj5q|JW8Z-@R<ceEz;TH<s>_Y6|G4xQacCJcp1rlV&?;l`j2ym@pJ`-KyLh$Ur^{+Qep?(9g{wT2q{f2Z~nRcKpMoi<MHb-78QOSDYl%H;(k*mYeorZ@?^pL?(gz(JwT~&1V$HTK!6O%f#nC<Oz=lnSqNvNHGiqO+=^Iuf}WnNYhCXrZshul_kNL0yq8jh8Zg!x2O'
    b'x7OP$67NI646WwS{IJh(e8ul}}~gCbzV_z44{Dl&Qghkc5B2UH52UsUKbdV7uQP-7!Rg0R%|!f}5OON!VRBOH6;v52SX3hcaqh(<}D01#h?uH6udBr1uLw1D<~et@ryJSkSC{UcE}{~=5iU+er<4<Gq&)CLufym3`<a+$5I=jp*Q%y*~ipKbT$?+tnk9Jw4y_OCUkjSL9+WcD-ngmT1h>qHBW^<tjN++kW6C6|P4fo?F1?v8^QG?T1-!kkWZ6+|QEI38;no9R<~fWPv!-~B&MQa%Fjw&OI%S3Bfk<%c5ZbNhoqqBaceIcF6@u}H}egjTh-xgteP;||$uckOhMbR67P3VhHpq-?NbC9kW!M;oU)^*^~BlZ9enz3Trk4B4M|fv+6P0EVJf-hPztvp&83Hh>F7ucpV5vJulC?XB#7_$%lyo`)y47wRT!3i7C3k-82nF1f7Vu!K4IOq@isp@k?Qm78$jNb{D@z8j8O0~Fg_u7{*}I0g*O30&GBR_(WLbsi6fMHWLTEryswE1<$%$7_ojHdM(aOQP1s^E(k`mCl>468-&tJ)%oZ`2jo5u&-Txc8y-+fY^Hx5Rs?ng+p~*01Y9kGl+V_f8(K#TB)^8!JYeKs|^!^7x!tv>R2xc0rx&1MOGNoC}!#w`MAV_UNGn2dBKb;FR=o9t!yc!{A7gklIm==b^YH+R90<A3Kx$uiy_ufM+tllhkeJ2p!M)$YWSjOvALd*?ai7q<Tu_-Q6JoL@&=>X){2zQk~G8ffCe9elrlHgVVx09*0Bu*R$JEXkoUWa%WmS;Z7BXhTKm+Ot`a`ZrxQ&v29)q>hMqFpTzU{mK8H3mc~NXqp`NTjidQ=5Mt)?T#C9|~9`hy%X@fW!)EPc44WKUp8I;s*l8myVT(N#Q-AmRL&L*rYGhvZu_%6B<tc@OPl>SXOA~qKUdOjtISpBz&%ytRNr{k<2Lq>wjTV->_l1aHz{uy1Zl-=+bCt{8~3Xt%Cdby7;n8lQR!{Uy#r8HEVV`0G&09Y8Pt1N9WF>1@Y?le0r8}=s$K(Zet{LRzzv1Gi)zHVB;Xgq=B0Wl@T6ht^Y(E&ivn07Ay2=8(qlDd=k3X4GhfT}#AIU=g&sBM?M%xj?9U5>qOZXruu`+K3BhVORYO_yQpc75*+z-785kf?|-3)=k*VaGzK=#(9Y(6cJf3*~6Fbaye|!4=VM$g-7nC$Lx=<aEs6bZWG@OEzIlx#sj|QgpgY-=5xJY)_R;sA!#5iWJ1b`bkM2lpk=pL?9jR?&y)(#Oe^c<dUKVJ-gI2QwBt)+iBUCvH6>&8Mw(*Hwcz#tL_iqklM4Pu{^sk=t_nWS5t-7$o5amp-Jh%FshYK6FKhw;@Atw)@;E{lq1$oa4&Dqa4yuY7BK7i24%(y+u!|OXL0f>CT}MLbyDAdN5>!ch<p#}QG$3zpxO6bi#{+bGw$f5tFNBF0qRHW@2o6c54%SZfJs}ioGh5RlH|@hlk-sVSM$y@1Fj%h#L$6znqx{HCaBvj#iY%&2HHL7KmfEAA#)cQeB9L@T9Eu>N}*Yq4?&+`#eS2|PTOx~XkZ}H@SkIDx|J4`+IE0(RD@U`Dt?O7&7P&8`6-DX>tk)4$j2A<*F7Fa&I;~Z(@pGw4;o8P=QTfM+zV0Y!Mz)*6k@OoVD^3WW4KV%mPnU2hlZoRme%Cds4bd_$)+TXn}y#%VbzXQJ1eV+@{AIKlUAp-GaZ@#ewH~EETtqx-0eyL1Xfbzja5w_CA-|LrM(FTOkm_<fqPus@^>fq!K2dGy>d%>g7y7lv;!#qRr78@h(>iKqU~AbW%U5ZyKbIoe*n4bNh1F{y!K-Mdd{J8oxkcONk!cFaJQAk5}b@!x8I+{z`M1P^p#;u=j++u71`jo;}KxSLk=V)tv)#_{iy*qLEu+p3YWUJe{dWbCEl6>+^=$kv@~XZON;WR<!c)cQrSHYwq=2;*ZSkSe{N*5OoyB=6`AG|4+N~Q&V^)nf(G=CXmA`K^qKYWJ7NZ^eN8*XOyCnZTov&?8~nDjnSwsIi~s0{zW(bV1o}MHUddSJRsO-8DXnzk)Y?9nR!T-LY'
    b'MezS^#ByUS-*%+yLRYk%d&z1Q7>^V=Y1-@73;)I72X82PqN4GKZSEjB3X#&*@WvWxK>dsz(z&GDpDcz2eQ@2);G*s%0(;k#+)TPk`xj1+W3zw_@a-Ziil6f&hLz!6D0km5<{FOo&|GiKP%+bby={A^s}9L{0`2VIpF&2A(W){JnJEaT>D#=+07Uur|=76CTmzgyF3Z(?Os0x7pe^}D~8n1gYagh?i@V5*v4jvP2m`Ogiaj?q1-|lAJnTx_;0YR7*IDc9S4ZPHHYU^Y`;2h?b_Q|<DD8EzLPD3q0gPsMy;jGRnm$#fgy%j%Zi|(^_PvFiZHK3G|0N@8`~hQ+ryUob)%hpJ*%_-+i+Mx8OAHRN{BocF9Em-zT%1;fSelm8s=I(Q+M5dhrmY^lxh4^`(L1%x|}S2R4S3#jq!KP1-i4MNzL;03DR%EvD7!ICn|u}PN}C?TlJ8!k|bvDY<euGHcFLain41%|4HA08U)kq$DL#A$t?$&4dqYg*p2H;R`GXHg7mH3!Hy*jPQ6RQzm^O&O3#Bzh-T`YhSy2|SRdoZ=8D7pOQ|Bq9;B%-eCa=TfR0vCAl1CeSi172({M0l{tlbBt->^(<hbc)+l|@wzm8Z|WaSHwa48ShweOv%w7M$xAw@VTeL(qFdXr~yH<`zLC8XcSIXH`ujLuUm?yqSK1>G5g&UA~NLDRsn=o`n~Ve*CCTEgku*{@T9)VE3a96HxhYEIFt0u@DH5(r39)3I+2lDJL080vRr-pr$fi!2`RgihENP6U0{o*Q8D@Q)g5z2Hd5*a-)mdum?)k{M7K)L8OyLLiRb-Wa{hkEQ1Z(HER1^Z^@g1?<tYx}8huQVO>D<;nY*4-Mr6E!!G$@tUHzfObe+=%*%v>sk#M#c5O4oAOo1=m;{pU&CkhCx?dt^n47q4pp$!u-6WC?{{-awt2B*dYZOud<~OJf1gfqOb@El<f_U|@F-UIbKmCRf2Y8GTEZ9V{SyrycO0m8!npeGw!!*e!0y8>qk%q!+2_voF2K<;)}msS(Vjh|)3uO0;T|XOwnb6@6CAsq_i(HBfC!N<zj%cgtzRa^`AX<HTg}drNd$`W`uU!4>56)~hkFnQoGMY~7MFwu+yfGt^oPBW=r3-F8&e$e6k-exa*F3E0T_y55(PS`J0jU{oJdeCZyQfZr}<%S?-B|sD4uCqeH<ogd-+^=dp-SR0o?pH7N_Zua`yE({(Vo=-dKeOTbQ^~!sezkzH0FsI%1MPD1=`^c#V8lU0k&25Rxc1)jn1syTq0Vf2u4D0$##;4CU{{sq@}1bcjY8GVpc=C{=ax#8z5C9gDC4e&m<v{^}gF;!?`9uGYl-x*KWj=+`0Pd1ac=Yd^?$)?;OFkHU(VJWi7y_6ntyW4y{6_6ioFkWRp&IL}wrD;!?<Li+)Fp?t|SsN*Y^x`i=;sSkrgNgPl&%IVriR8ayiCwnV*KYgry<tw+2Vt<pHU07EuDoY-p4sum2Vz%w}w#1!4hHUtl05_%As4|LzOcy++;~IA^WrU|r=R%8NQ(N12Dr<1zv#XQgzd9{T4zIPAxb)LZQb4+^0bspEVLT^x<%<WDs=7j96?qcvqOVD4;D}m8Q7}1n*6n!#Ty!Gz=C}m20usUemOJY{B&%ou>n*3YBAH+CFc7R{3{*N*QQugyt6lxW)ZWC?%p3lx9r+xZO!dL4(F8=qDuBnPRc$%cdN8dt>t3SdD|Sk3oapPQaqTgKRh~^-P4)Y>NhlovY}+)YyWs1tlcg(?NmQe5&@u+Sy-@Xs={%->_u};JKCuUvVyf3aG^;BomEEHF2z(T0I+@e$c-OhviCx=E*`b|}@}>PYX>Aug#}Ip~49cuJhL<Sz!|xhkxu2&a)4r!ZbwDA1*<s{3II>65Ik=-pgFTWw;co<gx9J_sT-5GAAfeE$as|s4;(S3eT+SO^ii(u_0o4Qr*p!7XQGw`e5al+^r;_H~zjqc(JVQRpY>zxV%~l+GBZOGxEAxZMg*2GJRe;Af*Vlp96-`cK#>0J^C3HYf!1q)|yOakNz>>P{d@M93cfmfFO*UA~cL4tN%}>CX96*cd8H-z'
    b'-m@5Z-Q-;&rT}8<0K-m2t%S?Zus15VQ=U%|-AY`P-<+oJzd{9nmGzxZ`N(H{83O^>{VU6C&`jBdzn|=WS$?){eY5P-Q%u~KUk9sxcT&=?VN|a!3m6=<i4!(;&65yNeqW5`&O-x-D1cu$zaxC!x_TkWL;YPmK?+NzcRk=?%@$?A;l|GErvb-{zYZWtxV%Bg1Qg~_xovqk0t-6gTJ5)FOZ_v<#uZL$Q3wr#}HhnUz*_L)ul<?O<g6(smE`5LR$MX4ZcaT+wi1yaNngE|}I*pY0>hU2Q*vfcB@I-vapcX89W#{m~KImw`Zf(mFr>K)APts{taUD4;RnAQ(?M$?+e&R}0TvdjBpZ69-^*j{#DlB?X*!l~00uZ?iT9208LWgc0yxPv@`Z|$GTvn)!W@Bn>U*@D-;%jTuGFbo>^lP$}+px1(Bd7C}T4V(n-01lj>YB^qpKXwM06XzDX28%!i|_M>sTVjBa6j6q(l71%lo202A;2}U%~g1|W&t-~6g@-Zs(QN?B}hI}eaOfiQWOeGXGumFBJzVsIXo+Cv8-KV7x_`Z%(F7V^z5Zw5kXdF^U;xcUrDM7x||<yM(_0{<jo89O&l>B$fpNEIs%h_X7)CM9Rq-4_zeca!-ZS#IPd<jX#q(1iK7x;A^ExUaHFynQKL`=wigu5S8uqoISIf`#g4KBzqL{?Zc~S{yhGW6&QjZ`kICnS;TLu9znWlnHayV*7X>Nf9N<Z`b#Us=^gdaf8(KzbQZi^nPe)!7uXsh#Lw@5sIsb7Wu}=>jDqNd7FhH}C;H3nw&sPhI(o1x^S><O|hJoyl3!`<OMz;_HjJ{sn=a{Llw$got+Fp`i{=1^zjaA@Zv97&M^8D>%_%EWfup|t^kvF<vuYz@|5Y*jGLJSykL{h*L9Yse1)^q5Yao|wkma904hB-vDqsHYipWdi+l>-?vl6dn{{sycpt9UI$PG@Wptq)REYH6S0bYr$YFh1|Rpym_Nv6lVS*JYE_{|EAzDbha)nsY2sndr5#rUmw9#ql^ShlH`3gHqU`Wyy@J;>Ec{SM*v6@@FlYp_WfOk++%MP>kFN&pn<jf7{41Exsd^jy^^e79s=1_Fp7T7nObF?Pocfn$T@_&=HYFM&gQv(!W4XrCTR}jA;11>%Lay&-wB@$jloo@toF9b?lJ<pFiru-l^?0VTeV0lR4A)UE^F-W9n>zH`Y)EP@-v*-1%;i)(foN>D1)D5;4|OZ}f|-#~E$W+_zP-o*1(~aU0DQ^gyY+kt9$=^SBgiG^ydM$Ef*rfF2^x!#v6uIf7{qg7-H=@-KdbEd=}<cAe|bzi>-YwPP;a6rgc=$u12wH0X`iIxI@3L;hbxPStl3{~ORObS8lWg1kn~t1<MexBQzBcd=~Tw+e6~&XMFTETZ(DVZ#@;WW)%aH3QCLl{VVh`7owOPvyQ*lCqE-7DObIPFI7fE}fTVpTT@l9>*dL`+<`J44xDpt&Li4X4O)`7b1scAtO}@pQN&*yQ_i*^B`fC;)g+y$hWHc>rqTbQ})`Gk)SpDs4fnx1mbD1m=?khIzM%#U0)dUYk0eZ%1z-~+L&STuR)%t#LhMY6N2(WdgyGsboc|j^uO*f8FAISgXdw1VT&nkR-5&4`c14X?)O<Rbai7hi1tCBPB%sX+N&rWJ_%7rswRrjHF|QPXEx}%z)Q#93Gv;hFmstNj2qU&Xf3CrG>}vja^%GTtwA?FPBmU#h8MkYk8!iSgd}(eB;L6f?|Dbq)!p`I?gHsfv#K&loRNdt+dPb|2vTJO_DlYQn@7Uydm*^N3wkYKf(n!22~jbkF6eO<EnNv34I}Ali0{V>9qv)NLTCtD$YHZUJOgBO4<!~)ajf96N9RB1YkKh9V&y(Z6KE$(#h-&Rus@pV?631Eq+?V<oB?YAVdYTa{`CU8=$Brs%&K*H*XeLiFfH;aGUEz~#-BmX@Pa6sWq1^x`~myLLBP9_OmM#dhHm)E#BBKqBAnoFzo!aVc4gt)8zDn9CE0x$P@NUJe@QRla0q(I*U|Q?<Mn3h-spWX`*+Kokg9R(p%06KZ5(g2xLU)0`D$2^zO1q<q$'
    b'A@JiQ1Hp?Au}2YPOn?tpGR-?MLUV0TV46Q32Qy&Bx{`rfRTaF&|9fyh!oHh2nY@@4pAvQ`*q{0_M|(5a?mTOQ5G-22NMXZRq@3!{+|NZ!syYoF4-_B!(;^f<Qizr4I?%Z2MZ-h-95u3h3A+?<rasHRc67=K{^Op}+@J7L^k=IB<6Tp7v(S_cbnNfA8NsSV^5YXv4vR4OlC}(8#M=vQ@w@xVVf`g+R=#P#m;XR}Bx=ar3tRt11|sw3<ZCg`tQM7-vQ8%aOis(rSM(ky?#6=*$Y1#DMl&k^7!m%mXx~4~-oCU7?DBSVNdbnw=bqFn`oqMVQi#1DXz66~(Wpg$7YXj>&A|-IpMWduMad-XBB($%1hM4$knJ0UR%3{s5N-6ZFy{`NY3SXm@bE9)-=1Po#|kAlZ5L3g<%zis4yW+ddSdsq%~eGxcxM*B04KKHH-+4e~x-Pc-$>Sa{1Dt$f|yt5<ekc_w2tl%<8|BlB9`2vE0*!`E!rm><!}WB$hieiduyp<fd-K!kNgX%S$Dw{<J3N~d?u<5r&npyRtJgcJ(69j_L!$(Fi*fPTeltCQ2^m1G549%SGZL{M{gnX~3UxlcB_N`a_=c|4xNg{>!OZ^sH1XX?f2=E-cDZMEVKc$-q~L`7az61SRpXL@EA5)E<vUH{18snUZaX$$fHZRik~tHWJ0#4;0pDop1}nD5B2+3SaNgfB*<$4tP+?gp}fm!B8O*VaN5{F_!wGzwXxS@>oBzMggC!_g+=u*vS<HyCVXto(>n7u(L4_+0WX_Blh)(~yQRO`tiwUp66$0^&3RVX?cO(D*^HT(hl5@uq2E!yI1rR7XV*IpTzU!L5(Qh}DSb$iWnqFk|)q8SC2BHc+ngLzi}LMI&yb0}^bLl^76_vU<^YpPsFoHM+<&>IANE!kwyNuDWEjtNX)$t>NIqi<S7BJhGc#+*v?P-LN`xB0*kcno>G3UP-168<T3#To*_l$n`0M`1?aaCX13E3Qv7tIN(Zg@1a95^VaU0#$g837n$FZ1m@x5S8!I;B?QIZpV(d!&~gOgH8=A4VqN;%JuYvO-euDNouE_ni=jnBt4oEqLpaOn@71ji`6&12KAaj+<K4SXLDt*`L;LLWdvu-vg2b}5Gq_DJX<6q`1|N>P|M#1<;Ln1Hb;{B6Cu=h#H;yDr&0-YyT{N;(b-(7hW{Z8IS~r&b0fjS56*=L2{(_(JhxN_a?$!dnQsIi|ik)(6vxgI4%IQu71s#ZFpAQU<CVi5Rfy6Spj9A;FDdZOG;Lb+I>LBV>b|spWHw{bs5cmb3D9h8`fVAfblPwtyB7};)-0icWk!RPD6tdm(aJT)g0{WD!fd9}SnIdMXU@{@A*=4wt-7+$BGjEU%`Mc&!Y$`h&>0Iwy??!yyFgXivT|=ZgiZWNEtb}__qkNxX@sSR15-;4Qz1MdOZPa+}Op~by@J#XcxB#we3}$?@@iJmKFipe0g|IgAMP-C*)B}|h_Hd_g2d-Q~@<ex)1?0IinOy=ItDCMCUI;_wM0h+E<c_~kI*hSt+<Rh)r22lQe-49B55<%k|J@L6;Rc?OlCdE6#bo<;jpN@PPrm_gS9r{{E355ZHQ2uy&AbG7(II2f{J~H*@rJUVlSnV1(}fWa{Xj^F4t%w++rZX`rz#uceJ?^MDOH8p<23(ISB&*fT|uLEEcLXAD<WFxULfI&QRROe0L;H1I1rf;Ynb%X&modBVI|Z_?z+6s$dO+B$f$dQxJDKdssE@2{dld`x9TGBs#`YoYY`;U4Py!QG?QTsHWsV<?uqsr35y#LP?yZZxGmUs$hrYN>S7>Zdz!^US_x8;g-^2h=ZRPzK}oPBfig7rrw7*lwbqW$L@U;fxwtagePZxo{+@$GcsuN&bThrmX(A~6g~o(2&W0K1o2mzB;@<qZG@qHPagC93`m+%hC8k3HA>aj}iiPhfIO@`!6yh64%S&SD)gG><0Mkf20kasj(zxR)D}f$&)^F6)`5rC}kr2vXRlVJFx_l-elBRs`((wSlV(#X9ZaYsTS>S8^d~_9|{Rwi%57O8t%@|?K^nDWU3Ua3;4T2Y$)IqVE'
    b'SPX)zqd{O;<62#nCvxB^Ivst+yTowy24wewJQS$NzB&D^Ow%%phy_<KtlSdN^mRk^P!fMn5u<~!Vsq*mMWrby8{kWws;SGrLUr%?Wiv|<9(gla^d%Q|F6I-2!T(MS1Pm3rhw|@j4nwpPBJ6YgpR{7$AsZJwz5J*0(5H;wk^#m12Zm8X{R@!?#*Xsej`weqf83?dXMDokE-9gPfgzX^y-;>}L=$X#wWT!c?j8uRwaRx=z_zB{Q|m0_>&-}Oex`J7>=M%NHqsUg$Bj=ExXqMe4>{8pKHJ5UvVu>xR!jNP!sl=SpICvY$u196K01uHHV2o_J-<BzuJrEzH%s)jhg+d!eJAr||2vXHws|A=af>7o>(<D5@zV)dQV)ebX@&X34znND4c0&N>IPGORlKzFuVGRzlT#8_%W>oQHxhyg9X6U?!h|U|1<Plll8)1ZsdN<De%2M*<PRh3TaC^MAoFUeP2^})>}m<c5INRABQ2UJWHUVV5@aMEhP2u?Ja1zkpcl*=gQr0BG#4Yf$>wghfYI%vz7PcPAW80m(XuqdO0%Cdnb8?~Q-YL1-XIdE?i>$4mp=kyE!UaD>Rfmlm4xG`X^U-(&3AaZS%SUGJiORLt+>kiO7}V(hDvnqTz@yzg<V;&Mo}hF7O}9$=m)Wy)u>FTfc4(pu&>fyYQTaut(Ykc2GYoji7C93N1w7!JE6pLn0zu8L(20`!a0RayWXS`@PWQOQ1Ec`DP*l|Zh%jHHhg3~r0lvZc9A*_?6aaWD?TT+2pE?`ADX!^tQ#0Xj?cOj@(JBfF5oJyZMF9?WKm<f^Ki42-dJCXWSLTUfu(0W^;Dsz><cW0rM24ckj`N~XSEJksgYTuPB_@vmOoa()Pk3h)AO{SdZb%N2DFZ|WHjf+i=<p(lFcL~_mz6}KJ%o1n<)5Xm!0oN>7I2^s()VTK)?3VgdL)ROQAMFp0Z#D+W4vNI9y{JtXon)=2t~Hi;m7)@7Tc-5gv_Msa~?sucC<>_?%x<D%ztWsz=X-vm+_&q<m--_+Hh))^l22Ti0ZwR#-fYVwiT1#nh`VcsgJJg2`1u{)s!6cj0rqi3t>*V=-c0g+#1zW4^PedUBt4UdDohdKm9$?k~^@99@GCSKh^%y831fmgdvxlyb65VjGf6q_d_Tx7GKYF3>$?G<v)pg4Bg&s-Nk~VM&R>Xg|L48D#{S9|P*rtg{6Iv+hMdM7c{Qj^f0!r_$x^=ZineVZM8#<s<o0T3x745Vm5V9h?DR>SsRI?QtmMBa5oTc-_vw-Mgh9eebR+>E8IL(eTn0T9~DYE^9l0FE*7vI1C^yuY<32IWvR11IT$4Jd#6!WrXvBpfT(_R-7l{(||t#gu+Aar^FoaM^yG5disj*%-(8YYV$<)dnEMFb{1=M0H`vP-T<~TCz2DO<`ZmLk~eA$vs2KqOnSiD2-V&CiJRZDF#R@Z7RI=?*{DK^iUMI!@(P$Dc5PTuq*KDqzlCaITA}EooJ*|<wpgqsksIDG`dTJMtCsmNW{$%l^x)XE<k{wQK})V(Sc{ot4;rKgS`cf!3ta|k=PnU+4ui8hnm!aZ!SYZIX~HUos-rkgstk%f_9LGEs-QHWf6kW<Le!_xg6(FYc*7R7+RqOAu~cC|vTI=KH(!VfcfZW-AGN4jJ2Lo$zzsFlwc4<%`4vCJMXq^Ub47BgtSTI|_TL`%;HSI#&hEtBu}aVFFe5aC@lf4?`$$D!@|6OpcCrQo;NmL0xsqZJCXonN;qX1=MDeU;CjjHs@$uTg*zkl19U+r|hPK|L8k8Hzah5McuP}u=3F2~o9cyUux;&~baUWcG@3(sH7dCRqkBjmEn8<a?Z4Onen5*FEd;IZu-(pA}Azic`_H={w!LfDT_AK?`p_)|`Nq+NPKkW*#g9gp~O6;rA;RWp_u&kaxzKVoJDYu;bmh%-L(_!*Veg-P$Ax{aAbMjUiwwex=@ib9A>+H<=rFhlY?juWbk24`->Q1>vKpjt=Un7Xq<o7DIEOo+a87HWyGh%x}|8}b5haXHQsS^AfS#wH_HzQY|14|5M0N`z?>l{^@_$%iEyk=j(<S`^~u#n'
    b'cLUpO~+gX8~^#lfM}eKzJuKC<tn#2wB0;}|_|g;pxBTnHMOeSWiGCH^?rs-eYe>#DVk64s6l0-)k33d2>iIkCVDoY?wScC7yi_K=JZH9iX3c8=#`_PuJ%)D6CDgq|7xs^H)o&|??)B$oZEI`(5{6l>mX!WqNiiO#geQ(Cq|=Uw%LIk*Eg;GS&vuwIfm0`KDX5mqpYwfd2z$B*p2f$FvqYd6$~6?J&=4C5$zzH<~<59M!#Et<DmI7!cvW%W7J!W+>E()!re#9luc-0eFlG)dbEIQYLiW-_^ih+5I$$L|Om#q0f5!s8@!I|f!TyI<t#P`H+Er&R0w0L!5kn>3A!kuClB2@Gl#<1}VZ-xY1PGV<IbGn#&!v9|R%B2Op)s#l@!7V-Tj>g-$2S?V+%wg0nLy85sWVuH$CV+4hVUr0pskPH?bo*e1YX&ae2JeGLTb6CUPh9eYw_{m?Ou^|P;?Esf3%rZrV2Eo*Z-yoM}1T*ou9Ut`zmQu$Z5@CxZKMrW-aWy>rpT;{Xd=zop3i_4%llgOghm`gMKwdl3RGXxHOVtF`%Bj^`pGA`yX7<MSN39ji;Mb-LAh1?im1(IbQfrcYMNLzjrWJtF$uNk+zHi}Wr@3q<0;|K2>M<0&suKju7Dr#2`hyi+j@o2kPbC)(-xd_Df%G84xv+P$Rg)=dD=OaVn<6n;uoIFEmywl*%7p|C4oZ94K{3zn<4=CIs84P7!@E_l^f{7QI6pSEG-~K%Jz?@b!=b94%mMElc5xbEqTi)x&8SNR<%Yz)HRsBiAn@5QQcSON81bCLH;ms~JlJS&hf3gbd==wwhkTfmiNKZclCDa#o1nhM$|q(!J#GxS$J0Frr3dv@`#aCRE-!c_a_c1J)y?4ChP3IS!_zaWk%%$dA(?boiB^nwTA_O+*}5kL5Jd>r=dp({NVqrGVLQzf?IY_^&_4OWdlu;b8F}Y2AmV7wt_;RvD(QSy+5grOCcxQ<;ah3atwvB=1yg@6a1iTKUYqd<o{SYcvMk}lx5gjMggB7Rr+S!lrU(?#4%>O)$$iqwA=83ljg;+zgj}kHFQwx02J#~3kIQ`jc1k7?qUBszo_h6RwO6KB9c1)opkMQoOxz~-g@@UTsK$t<$Dqzh@K*T4hFyhpEQRy92vb@Rngw{u-hpFs5Rz4vPWJNVZoi^5SI3+(fy>>BuABHA*a>nTFsqEZ<2oSW8MXO(cdc6<^LkCj+E}p=oe#)iU3t{lSmNURm&Gc^-lZms{}8>$dgvO9SVBnEXlc}fp;PP_tMYd1OI||Np&hd0X!$`GSAPqxe?l@)9VcQu{lZVVhCtTw8s6AxKnoGXC4QXf2xp}+`-2?4vMsme-fv*E4CwiVzCZFbQ`>q!FDA3E!i;W-BBHEwVCom6H<hX~f>ZQ#7vauI$<a5CJjwlsmI1SR%*=7N(^@brMrS-nF^}H#-*GnNB#ujaooj>)b<L<J2paXA_tVKX2s_2*^Kr@*c1F#mAGlWJHc<efa&RF+m^r`TAZq2aIDWwnhD7QaQqU~kc);hkDv-uAKz~s2Q|;va0!<y<Qw?(-P#b2%jj@`Wt!MuO@JG1Ag980PYccWg4~E5%^=p}vq{^Rt=DX(HeMdF^%SI2!O{*T(&wzdQ#WmzUBMpYBRTYec6yJra9{{u0>Y~jF!Q@Rh@|0itbR2h3nJ*NXfc(fgp4ErDFS=*NIj*Lk`4RjAN_uZM&Euf1#q~9RvCQ=XY7-m?Flo>}F!4(8Bv*zvrZWsa?ISkn{V|4eP}pt&%Ikq4_p%bmU9pk-ITZ>KKfFf<(`#Aj+o|EF%(oM$dhI$3HD;xs>X@C0(ko|!`=m3ksba{zbJe$L!x9cJH9WWUq#+fI98zhj#+ImjW+0?P;T%B_YcQyazPKh-`j8hxzE5q?d$6<45F-{>M*Jv?QU2);Z~WqNXzl^0kM{9}$h#tf%hra)?@l~NOa`UB{ji^G6L0@^b|<vMJ6;U`lLH-@45U4Ricx?iWA_kKWY1PxplD$mCx8m|iVjzh$YPCqZ0BDEcY*PGx@o{P1du2e_m!Jxb0X>b^^H5InpXpy-(BdtO7wh&k'
    b')~87;AMWru7YlLf}kMv&8mLe#pkLws>FtZj06q3@OHbIdS<mL&6&M;m`O;(MXBDY1NV#AO&)Jan79|D6+Gp+a3hOrjP%oJ8;}+ui`ECW>Le0hP>P!&3bteW`ewqRVz@@R%}EQzJ8jPatcK4n>$XKRNnA-7vuNV9Q=H16JgOjE{2f*l&Vj>^&`n>j=SmVJ>K&$~%ej!$hl-L?QlM%zCxrU@8<k4rS7RKR<>xTuY~$W;ZNOu{Z>32SrsmQD9B5^>i%{O+8*%r-b7?Yf_(AxI17W6ldxp&kLN2ipx(fy(wnKyBsP5;b_V*xx`H4kX=&SNHzm4!^|7MGtU#+KHXCVX`*NV>j<;)k}DIQej)ATzG+3>A<>X6(5xw=mU=N!f>KvB)jI%9~#>kNq^x+0I7rvAG;#vuN%vhmmFQj_;fQl3@Y0QJXL-mEO#(vyl*A|}Ww$#!wlK|+&RH4mAq7*EDMsLP{Y^3F+cMO%3Vow2lRj8ayKwQZce04KvB;z|uza%9;-)J;&@(4sZvvJXpHU+aJ7Hf7$Y;>$~D_Yx|XMF}C)!Y>U3>TJv~r5Gi|G$H0~Xy;hYbkIDep==>!-N%UTrV9B&`t2zrjs>t$CgLgm%CCU5Gp(UNbvcz9t+r7d+k<klyG!4cf#@5NsurWSGaIqx<mtl0(4=W#?UW2j4kF?NH3;{}HcT|XqQ>xKP=)IVl=fuwc?#FG!--p}iSFI)vNodghwAoU&5t><+I1L=M|5~k00af9k7$Jz2yE%R=LDywD^nqo$H9W!L9@ricOqhP4%1o{Ix)#t;Ke4_P^eTeO_83lWLh;Firu%&bj!7)sD1dA1)JuX8%@&T60zmW$@GHfVMnlweW6+gHZXuAE#TMJ-A|BT8R3U{3id0~$9Xd_6Iw|Wn=9pe`_R((*Pnisg-Jwl_EM-aWa*n%U#(RwX1x>*643?8M_?5{M$>?ab6fDg)B_2}ya;gd$5i)gQdEOrJYKp%>rE1@Di+WOgPk66W|EDVj`8hh$}n|Ne3z1s{SVAtU7SHVR6MZw7oJ#Q@wNiGA~j(P5qdnm{hI=^e~`Y;PGgP+78UEQ<reNaUe$gC;f-c7XQXjZV}a2LCoFyAyGM!61uQmN?B#L_B0Oh+N5y%B9gEb`Wd><N`9_Ad1uQ9t-M(hej)B|0nJG$GBs2~EvAwq-D8r>&8x+@CYzi;3dg8gDMKoCd5mx44xaUFpl<C)7KSn1C^AI%8IpT13v~p&k9|!B1{@Q_Hhw3kUT>kgnUg`@z;UPE?jUa0RyvuJ42A7gQCPpGs32S`)lD$K=dCaOWf&#bH1nD$&RS9t`(R@u(5hxGW%ua$;i|x_kN(5fVV|?X*8)<<>t^P-Vlq#EbsLh+ox4QBkcGB%|9H2o8ISo>9u8C>;yJ6_OXL;J+fCx_T{ahnie&3OXPSZ6ckP7!EL5WzBxMPy=e0Ttxf%%7kHY+Hkx%_@?T66gTY2y<+-aNmCaE0X1-VaYW2ZZp;dS=7OC-+bS_%(*;8r|aywR?H*%<aB94}nn#{N|<2h`Itb!mI?y_eYd$+4tm&fqf8e&MZQH18V$j!YUZtIE`|(TP)3e2J{Vlu$L*Ory{;jM+)jD-H%g{mD)Ec4Y(aD<Fu~b;X<S0zbD0@z4_?RK7;2rW*qL`5edpLdv<`EsR}eDfSmRvY>H|rs^}%i2c(dlYOEd#rJBpG#+C>#?x+}O*HY6i-?@KN(^mn=O4jn{=&!IaW){i+AvJWl%(bVH5a10pX~;8u6r1|=R^>#ZY2}h?KqlTBnG#|6ko5hQ<#3Yz<FbBZC{BUVEA1`V(o8W_xDWM$Tn#NLj&>{mzRjGHe8|mI8CBRS9_0ONP6;J>`G>_Nas=%%xb#&xtC*LKW+yu-w;+jZ&Tun1`k8Ay(u>i5j64mO4$n(6>z4~FW#@!NXc;gwU9r=JJN~I)j`5o_q!B)5XDcq~WX=|M&B*%9XyGr3v30!>MkEnB4@=cVU!G)f-uNG%Bxg<CaM=PCJ14%(QtF9RKK>U%lU#A<ZL{s?Y>VwzDX1OanUd%IOva96V7fuK_?c}-O&>UG%Ku22RQ-)e3ICi'
    b'Yxcs_N<=`1Br@1jQjVG(Ke#zVJxiCkdS#ZslTYWrse<FcUcq_*o-_J15P?v)LHO+QPkVK?rtMy|YFT0Z;gW7%+aF`S;U6zJyl#wcMmfnT%0A!$)WHF+C+loZH*dw-_V=nG-Qa`OWaZe~ZQNxr!eZ&&j;S$g}!!`KChRGsY;ce(?9iiX+r*AG6=*NE%=ixkc<xKhgj?f2;hd?De;C^|sQjXBicZ)or-+DiJiA!s~gR-K>E18dG+?s$4QsdPq@YaDIbWO78^`?IYRB>CL&6Vfz1!Yqi#th*X`&(N#AN`<oedMX41J1!L-5nn9B@X+@y!>pLkbu<8l-EC8e(hmJ#l`xS;A=iqWNXO5u{=k+9^KEXW)T~ym!uM49n5|&1DKYcz~90=%HGN8UIev_(9s<Wm)1$0Eb?9gb9K890b0l;=m))@ELZt8-T7}^$|VE5c9-N9-LB-(hviuVLWxqf)x!u8$-S}R9y{cF2xGcfrwye|e+FW2HvEe82zWhKk*-`@_`i$KfY9g$?Tqi6jvDKiqS?W~|Np-1Dx)+BQDm9Se9`TJz0O3tjWj$u^zOlsxE@Gu^9fEt@()1%<AkWkv{NdVF4tKkosa(DsJuB)p=WF<_sQGW{j(tWE|jfgO+eGBmIfWqW`2D3?pGArsJ<fgT*_?AZV>^fDZ0hN^V~@XFSNPvDV70*%k5`};schng>uE3r$jut@G2KKvs_Gp;2|u6A|dI-p{AiSM8KmHO9dnBdU;pWed=}H(~u1=lG|t`Qa?A4nRNAeoP$xUW($}fiK#f|7P9<hd}eygd(4pZTl8owls0O(vm|hM^R)GYlt>1dSdNWP;in39G0ivQsN#j*v#ct7aw0fbloN0p&um_N+f}D&I#M(tZD*x0H^VH5gOL7zTg6XEBB_VTsYtbbz`6G+6-aF~tC4BYEP>gfx9yp0LKq_Zf*3%FZ=O1#J9S)s=PTjxyNBD|I_l}(R@tM|kdGI0yrpsSG-MfBXk`#kb?u<mvuK&Svx{5ht0+(Hh-0?uy2N@FT(6SsRJ7S+7dU(hf#Bv??aCg_L<LpH_+Hh*it8&wkwV00+p;4mn?^*Xm>@~S9KT;JmTbjOUcC9D>_G@EP$x2{V$}xmk#=$SIY=vpsqM_DQ@=>PG6f1gv8zVRIx){=LD8XhEhyGC6FS6L+>v59#XMZU#%>j8@~0`0L&6nzXjz)-&KjcSwNmrVcw8Hv;cf21nFP0Kq6VngB;AcUnbH;tZrz^!!J4Jo7T;U47892OeHC}_uk?A`C!~OYZHKzS_TDQR$#SH?BR0L}uiHRX-7(w-*9a1tM6S?Wo4u(4d`IX)IM2!$En#7qbFKrhhS7kiRqs}$z2PH;f)Yh4!_D@Dw*AZ*=?z)@-&~$9j>Xawl^OsT2IyBr6sYTVEAB2wf3jc6=x3OE5goO8$`&c=vws+(=&25pgFEL|VNTRkbODRQXT&1@-f_{4QzkrUFO!J7UvF$nuBos`zTzSLxJM6**O#lt6FgPm-uj}BIoX}zyg?^33XyW<qmiUWwM*Jc6p;#qGT}`zqEi*QOL#!r8-jMTyBmhyS=z$8X%pdZ<R(Ht69AxIHD-?FU4z5jM<yv*bDIU;g9%QMdn^mvS$G*f>43O^L<YTCoE+?{Ut$2``B=Qy?Dh$xZ`nkOlh778iCRSlh$rG4QgbTaU1<(;`g)R%NUS*}%$~Saac-7CWJ&ZHviNZ&%HE9m1D3Iow4ME+S-fs6j$<u8Ku120))>y#HXru1>}{F73Z48Yuj`>t{i0;o#3e)F?BL8W@P=`p<v>7K%a5`d%TPxs0yyd_ql}63D^LK8*2*-lY(iwsu3CV1uXM`Q<BaU?L%<G}#7S`UDe`=qlQY@mfIN<iuMs638$@|gqoF_CJt78|9hB*mM*GgPpO#Y+;BnBPFYj_0dr1E2t+2~Vdp>27bZ5&IPC^RoN!#eT5V`?*sxZ`)xInAk&NC|!=TStME~SbqZQtUcDBY&4OawJVI(}GXw~^^emuUr+67votPl8IqqYTVO{1a!fwh$Kn-)UyKjgeVi8$lY<#<LqcjS~1Ii3QHn8_YCU)!jbpT4'
    b'S~eTr8`H(On8o?+0yU+2f^D5{Jc@7W@lSuOs9p+i~`d=EiqpkG~xBxK`I<_0<8b{UIn5WC(YFJ188y@(5_-kdFIRwq+k!RRnU{tSgrNtfw!~CyUgd(0fhiKhRI8+(>bw*u@tu*TUkTQc$`U9gefsRvp|lW7;IPORPE4vQ^AvAKGztV4<v_a$^aaA;o-JQ2W8T-74kZ&|1d|(@o`%wZmFP0q*Q7+-$)7-0U99K9P410uSR#9Lln5@oq&UN`Wl5+SSPjijgzrER`*I?#Z@}X1eYD3%>WDyy#Sn;Bse*hG_jo<vN2FC^){~e!y<Mtl#N!yQZrM-V8iYy)e14^u0H=oc?L;T(NTO^+aZkrL582Pm{)nQjnEjUUatAC0lg2n^6bkFOKWad)L<m;CS-!pP2+v?+Ov;I?F(6z*vbh*OT3iLHYXe+8aUuB~(>p{8gr~4*JnmzKNTkro2Hsv&s3uP)zNuNMxJUFqS~lT03(to$K9GPU@>ikS>I=JuP?!hD^05cRaBYJCCU3rdChwv3(VYN{Xl6K}nsQEIj5ce^e`0Vcl8EI@djt+ak9Y$d$qIef2Gm?9#hR!|tAyM*wE-#~wPD>6&l*KgbR@X7ysZUBVzN&!@>eqDw+g?NUl?V%Jd(IiIyi&943!kHM^Te!+KMq!;~>O<(7Wjx~*j6_O~SnGkZiN7<US2npnH%pKaq0OIF$v*J(CDN&t2a-&?Sw=rE)kZ2%&Up0=rpeBxB#uX{R+-o<=40X(|P$S?>Yqkr&QeixO2Wf*_XlPIwx2I4Uyz^;kH---AB9@)^1X3DQaDa_$xjt5M(BktJj*QDuR$6W*sJd$rAf%S<h<$eDwGnAqWEraDICVs_b?F=~a5R$XqfB!YfgHH>z%{FSY`K;{2lSxk%)qtutH(6jecR?&-V0sHZ@-|%_3C~%7Xq0K{mJ^T;*<;|pc058*`7u#^Q&5Y2+wJx51u<kh9B#fbMvi}r<wzQbSfR!$RO_wa^^2bvmUiFZ~5|Mtt4`|X#Geyg@r7Bq8D>r`d|V@b26=DY@hCuD){HqWACXSl5pMWGQ^R9a~Sj3XR|!}R&F!K29x*ZE1>C_-(WmuTkRlIz%PV+gGZ9fQZH^4Ujp%&!M2(~&#@(0=r||i3LZ{`jqO<Jq3m^X4@s}bvzE;~=BKZ3{#gAJ?-4B5tVq<G6|m<34dHR&N#^scaPc!R8n+|njMjsP(_ry>OR*((i`9zP2zJF6uZ#gBF_q&!dAKe{OpTs5+JyR+%V)*|c;g0<R$@RlQ|cE$`RDaoLjY{jNp+SAQRHxsG1hW!|8$qvLvDQ*Ltexob@<#^KD{!avtdC1cpHH_wvEhAbDUPcW|XD^V954$V83sTRNLS{ea=_gM@Ngh)_%Y(^!&)8L;<;3eF-m@t1iB#gNkNt_2AE&^l&bsGF;!9X3I^*u9PZFupdwgfA$0R<xHWWj;gu@`5kYFD{8(x+e5gJnNiIT#i5oOep>qNNJTJxa=enXA%Do9rC3H8EN4$O-GNbKJY7^$c85jXZ@ywJ=Lf`SU>fTw@V4;eg`a8XAoV8*JrJ`tu=tFM3}#iCGD3p(G~lz<rr4jR7c#sygy`350Sc>^k_9vgI0Eb6^r_k&pP$cT5hY9bSfc|^5A<nG?4_|@eQcS-q|09*m==#yb$_u=bw)8=@%L#vshc_Ee>!9?luSi^RM0bEYM;-WwyASGhhE;4A|g+~Hul7f)hf%il!AAy;Of!lJU@JGjI-4wR7$0Rnxry(pE@EGjcU7S7&i`~1=yjC-t^F_ad8AOD?J@jh?S|(dEyg8O*RS9YuM9+^JT@3S#XxFm_hB=;DdsyGhDgpWDk+2|M%#E2Ax`S&u`DVth!M6xG)%g`V81Geo0kRLJ0wKdu*1)EJIq2;{s;@J%x#A)j!k&{XCl%iEp@i64km;%McKVve5UZ=iBHG$JzSf#~z+Noc|s&3(Krsv3dd@JDA|>qf_I)-BHO1Q12^V_ZH++F%Feb!$7hvI<BUe`awbUxQ~w47%C}|KM=`zGqtm3Gfu*-VJ(p?Q3TA)#fVfXXYOt*DjXi6S}=tS_-D6Yptx7d'
    b'mgZw3B#zMDI!G<G;G=K6S%H#y{RBos5X7gbWBIsvFY}U)19HYbA}hiWB`7?liwVbN2z9@K?CrM@pdkL7u31xvh+rnEw*o7Ei+1|zLk;2?coP~gpHcxBA2S{Wdev+oOM}(yuBoIKBmO1M?rCF?fi!Y<Lt+KCIXFf)^39?*@}fHrWub7co+mms=ic#d?#yA`0tOv?+HaniUvpF0a-I~dHh_Y6IUjV>!2&S!l7HK?Vf7S>K`<wvvKl%pthIo14P=r*!t`xZBXNDQeiHFhq;|jbi+)Z*9*0qKw~cooPC@OO&KD5AP!n~J;=i;Hus~W~O~0VCm<KvKK}oK_)B;Uilb~@#i8u>i_5ph+-af5){j4osw$BoW-SXq}APRC$6(IVLbkbjtQfrCcF$wb|CMp6pnaW2#$^(Psbqz-G#f6wSwj58={*;rzZH>^AnB;26(bjxTWK<WxO_l3qjMB(;Rux2t54Y{!c0QPoa!$a%i_Wq0+_9mfFCX6?@7tAQj}A4->v6y2xp&=Kl)vp-Q)<r7#}W{~ds}CeI?YTW;4lIUc~Q)h&?0+T;^r6Q+7+c!cLZ#j+$vy<aNWh%inKWOyIa4MHTq%kbCcpHL7&An$wtCe1HzByZ`k#bO?75iXZF^#w+SxXNu7DZ?<GqgJ&d=5gj=8^v-Zi|s8&-2pETs-9QNY3Z#+yI1O`7X^vhV3lnLv|dkEW7PKUC`r>z?f)lJCASvbUo)LjuXvSe*D8;vzVoQqO(w)dJwV20*+4Yv6-7YWjw!<`P9LctFpqWYhUQKAGmATARvblSlTsgD~NhhAr&3+<b~EnaLqpOsj3${W5i+mr_k_)OKd1h84{8E|&z5fDY%dP%+uQmwf`-UknSqXR2wJKll`7}d2Mn_6D7C-QT(*s9yJ6fDtDdl7tg^#qK_*V5HgnH}LrVy5AONANA%a<8adDFN4-F$Z*#L<<nlIga0{%RZ&Iu@MrYIV$mMAQf0zX*_L(COS-v<F+a=R}h%l3+s~Um^p`zFgy>nLgLe(yRnJLnH5GjDyj&HvYI-3w08buuf?v>irr5PF6vYSEdkR)<!9U(hl~*jikU=HyS#vrS6*1QrVjykEJyGK-F^4>?C!~jsjqW9TmnG^hk}t&{Sk*-QFa~D`BudqU?NYFwa3prf=l!Kx~*qf0eXg-y*l@!o*BH4BsY#2(c6^#iW*W+GA2?lA_4-nNSX%od??fH6vu)E7aUX5XGAY^917!@GvmbI8+ZkNzt{~hUuVYQLF?$3>g>JmTi}!7^w8|Z$_#2RL21gA>L0RBJdplB$1DEgp`I_NEM;C>2>CBUT<5c(j{lkD&!sP!#9IeJfCE-kleh{YM#d%K8@a3DydlMupZ{oa=l#-+=ra}=<PI$rMRuTx4*7CW=iMPGbQwbpOaz)!4wGr4gK5b>0+bHRQ*vGCNQHoJE&yUDiP+5vAEmFtUh5irZ|KPLWb<LZ(;YHUZH+b)#PS*KhkPqG^@7=^C7{5M!<IM?MW=rZhCk$6k_jM{eP`yP=3d4R|MT8>ewz1x_UHHf8(wjjsZ8uD7!WlI$-*lUHDeH_(>?*XbQya0ZCEzpTu-SGI@WX%L)zb#woZ(qs6e2nGUj*q)W@88wx?XAHev227m5_bAJj9KQut!q!Lgb^F?UyOtr#SHTdt?!IvPzuF_S9?Z4$@kgyr#%sTR(Z<f_nZIqMzkYLrz15ZLjNQt!urQ4wtOmRvFdE#>SgPOCNWQRJ(1nTA4Jluf|S+_pe~;9-|yz@jt8&fZo3?>TCJx_Q&FC;nioFOne0-29jViV}JA#UQ71g~kq7z`RfYeQpPo8i+i-wl%0p0ie1bB#+kavzr^=3^!lpu3s$Y1N42tVHLAQI!fz7%kn9fKuCx2`J8awVhSJS(iOUe^Gf>(&dYPnF=?4tQoqkVfcmh58aVKS35RftO4s&?J>6Y{$xHmZPGy-YfLZ4zMqb=i(UbU9vi)o+(WtGUT9&xmmPg6G9!AekjN@ZzSp3Ha`0B8b>$H_TC|e8qOl;c-5V9~wAbud})9HDo%-fHhx7E~Hv_*kELgSSYX%B6rkR7Ib5eqwTYr!'
    b'g_33CNRECMUNh@wml*D)=#*FLFvc4vha#HC@7rDy8DtYyh-ZI#nb(Tx<wAn?dP=xOtnROF`X6y;+|ug@P_Sma9trMW@aN`Lw#Yfq*#LvF*Uprok%5jvTWU&)|s<x%1`MzW*SSkfhs@`{6v3Vy~J&8Q~FnQ$iTRU1yR5Ta&?zc7B=R<F<Iq(2C@(CeB*@?IyWR7gMRiu&XryLj^EbIehQL%O7FKomxg=l#gGN6nMT=%?Js4!x8DE;@)xH|%w;^(Nj5&#m)Sdiq+8e3XuC{zr*eo|$&0NzdNvcSfO3URy3qD~W%z&K>Oq3yLV7>|JSVDl!^QI2HJtg#tQJmYS7pc25s)S&u%g?qA|Ne?quExnZ%SLqJ;gm^tZ_FivBOHF%LQz*0+g<~kTONxr*kKF<}X=yaJ|7M>cBpK^8bjO=i;Ed?KUJ)Yk04jbL>0V1TKMY?Umq;F2ne*us&{claK+1odIjIxnFV&;pvKM0fk>Zz003xuf5mt*>Z#w$yhMavmwtA(?*t-vDuOD0(QgM1i-`Vo<I+z-jDr3=TutoZu5$6E_~rqb3r8RM1tl}CM}IJG0g%4F%Db}Wth)8uSSR$fnI>9`PnMg>SzSzyWfva3G^DW<D;UFxC1mH5Gac!%4~@)`B|l0Tg1C?)500o{-d`2Z6iLgovy=Sex(@@Hhua0<w25jOG{6g;qB-HDQ}dxvFvh?ve1-Yx>wp+tgv4Tl$Ea8;YH+$$$|1+Pu!?J`6=pb?1$dE3?gnS_(i7mwb0Hs)1?<<4!6T*5x8(dfR(pY38!gT*scxVwPW`b+%HSaK*~P6X7qM8x%wKOM1PKHCG&;#Sz5{d+jIG?gfE3AR+@9^ZatH$Wp?v!X1l*8Ek=l(YYo#Bt=p&hK9Yf$}i&c7|4USW{&@FhBpA@Y2_$5wH=dwBT2kti7WBRRA%euaJZ3{UyiwA(+?HVx{qGEP`ki{Yh?;Ch&e<w1^G^e8|B472co5ne}+~1-#-OC94^EFt216>G+Q%JUdJI&^=SK4FO>x#44bmbv>1nu&w=Nfu)ac*<)g^bEG4_ea=64z9+JX?KBs6*N+KzXh(7T#m~LmcmZY!qb|XixoDSfl~=9X%m;6s#kZ*B^b3XW|Jh#s7Q}aZKHp|B--)~zyFxcoL|$b3kp@mFyG*u`bz}2=sI2wkcE3GWF*i@3n^hiP$An86r?!#e=&qHLOMsdf%JLze_m^UT#kM1{X_rpjB{#O?=1ZC9sdR*;u44DxIVz}dOt^aU8xclJC=q6@Sj^3IX+ir8eqkMw{h*fua$KytX-sNd6yB$ETf?|w-tgT$<M6}V8}&050m405(^c0>9?^taqMRw&y)}5-sa^8LuKl^>mW8qo(fYpB%@1hd`tGjP_DBnsdN||0VF^=9g>c6XN0D+Dy^2nD<*F4<7UCgJrIyuyyc;tvalhrwBC+k4M#0ZB!TdimDllwsZUTsDOfKnl`tFx@eSe<#p?dX|86|yr?G}Ngmf4b*{MVv3w_E?Z0r+u`_17!3ewT|7ymNi)DbYB{Q}t)_iEz+2YPh5VN5Ng-$~~08ZXI?$2fk>@_NGkE!@49|J-a-k7?dB_$mGeUv>$t3g+wpxjRzF_tNyIG`PjhI0Rg3^0Ja@VP7~h9e?-7A1KSH(Rc5)OYXl#e6Q}#V7U`zCleuM-i^dor>nilBxoJIJGWkhJ+MZ^1qeHk!`14#(gfUU9yex$8*+I0gjY+UI{&MY9o(itj%R2lH`l!>LhXJ@%xO(^9b$4S3fnsRzaZTRi+aYT;1@O^JABBuxXnaFBQ0sf_-T|o^J9dbqgCNA^iiKOndpiYr2FRn)0A)ZNV$x7lwdSg(xYN#Kf*3;dS#hKB{9<f2%rQS%bE(GR<p{m>?t>BjIP2sx_m=W7bsb7<&_zxn-P7AkoA++dP+dK2u{7d&H-m2+?r}w+yV_t;^Po(tN4w*FXM4S$W?X`;kZOE6pkmEBcq`j=>!h)rxqZZ0I>4-R$1^42<6y<HEa@>bi<w)v@{kCT1yKoXveEVLMp;7&09oMuQ}LG4ed**6vfoTIR|y*=fLHbx!X%gQXfaHbhOOp})'
    b'%X}mJR>RLGxkbN+n}ePdE+ZZDz7yq&Nl`#jILtF{YtfzsnoX8fNe!j5XA}pmhWsgQOSp5m0AY)`h>bbOZ6!ZwOE+nWt=k~R=#4JvHj<)ZEkP3p7VOGDK&zELjn<fO20$5T*8d@toElX%5@=zy8FN>Z?f7AQs<R%t41ghWjtQHrKrsLKRb%38qO90V8-~{>9~@0XeOwrC0<;sb@0U^Py#2A=5rtVss>hpL!y)Yf(U?2ty?^3Tw%F5{NLbHn!L<SWV**Y89IFcSU~O_7>oMkFF3&nH8K%m_SG=kNx=Hml??l6AW58=WWX<`R!p;w=azErOGL8r3uEQNb6T0AOlnbbaQFPm=r;C`OMD*T`{}PNQn(US;WCNvJPTkIFn>r&ekfW`-)mr1R{dMD*v@LsvS~-dJhd88^6Q9t8;=$N`Q)-b+Uz(u&sP+zzqvD$U=`)0qhi?#Rmv|!(L70Zvm&uJWTXFJ15XT43`X9Gk@%o^LiCbEn-x#XWe2oSG#|U}nKX_sI+d)EH`4mK!u&sxnvj*u<*_imAhl8tQ7izBjA}Z4ou3i5?&x&(zYj_xm_t&9twUBf3cu@)n7V`TyF3@-M2*;SE|5c+19X;4+bSY*YpZ`Raj~;uM?n%CpCz;;>`DSJHsYf+V}8dDsJ7Or4R_+jDi#6e$`3!bg_k3KH9joexeh@)@ZIe;Qb5AO9Yr6NyP7fZL;K)`w>O_1p6-+^Pm(5_iNcF_PP4HOk!`EE2MwK<%Z=LRgG;9VPka1$=bbHFHbv^DWZLzIMEB7~X@Es9O_wPkuqr9$KLJLA&ianc>PNoa7J~i);ebX7nKOc_sWf`15#*4ob&M-^Sw~$)J!?6;O-6H2(}G~DggNdrd@5?E=MXRa7azl5uv!(adU+m*suY)w!*U?VBZ<)?2L7=WP1m8xFj%6Loj0M<OqSi?8^7$Im~S)}JYf41Bx!S#4-RZ7OM@92v18M6xk|pQ(B0rA51m7CsJ2BMb=TjP4PbGb^X?^|GC!!yzU-4usDOiAmD+0b<G|FFcg`D!hhFUqtYU8OCO$7b9R4np75JYzs13GsW$@O(vFu3JjKzx<<p)k>E9VD=ZLT<Y5WKh=S&Htj2f~25uP7^;Xk_`TT<A<Ied+1=M<9yS;&mPMxhJtC@8k;VVjFj=Y`ARZ@GR+Mp3h1jUuL9O;@fw<XD=IVVd22tlDUy>rO3sYjiCN50#!WU{-;$Io!>bGulD{D*vFZvKaxIo-ansjf_{^jihL7o6G@X<4le{|ewn?FzEP`XX}^S}_Sds@99IaT$@@^KTGWUM|H5+rarf&18T#NOT?kn_7pqISj!IoV-(8XroCn0hYUU+*!z5!|ha2b_NiGzR21&;#h-0OZ!^t0z>j*#Rep6uSGH1+g5}&XX!}%>SY6l(bc4_a#ss>szsj%2ie#9@h&90mQix{^L{ysm;^giXo*sYfe?kb8JVQi?C4K{Aml;ntj`Poj10KcornT&mx@^$&VR^MybR9PomRAO4k!hMa-I$NFA1ph8^gUyDIme$qef@5tEUI9Y)q_xht@k>z*)kI4h#|Gq=ZY&=pf5;HCw_bkUO=1cyAYh8JX_jO8z1O#1eG@4iK=>zLqTIl)N@p@C$?N`6-m0Ixq(3Z=!g6ER!<nikJ=Qgz)U>8{1t9UURKnPn@@n*4X)=;V#mSJQTB3@n0XQ;|_pfTj9LqB}$WK5a)6q(Oav`v}3yxgA;I_QO{mRTRS*ilOWR!swaV>DDbph8qr^xqE`-d6#-&}}?u(32<W_FfjM1fIGaR$xLIne0B6dF@hsMol)2*~46O!Am)+OM%e-oI8tpFJZo5LfsyBJ#Y}oTZm2wKlTxf%Y699fWOMBCh~%8~T`!D2n^8nh=07qG;?LROq3eXoozEKhnJpN@K0P*e*R5O0H97tAT@J?a8NCA$L{SoMU^MHP$5Tx;JA^+z2TNJ;rRJc$Gb%@m+64sdh?+-BHid*c6=KF@X30c_4RfNVQ7l5L9UI+qVNb#QuCQKizo>yjh70BHtZQfWd;)l|-CX3dvuibym>ON(_Fb)jM5`XuYL-myXp1T*9w(8ML6'
    b'_M$4+=AEbFPL*egk<vD3+NFl6%n?*kl3MxNLek9v!^oGO&MERK;aB*5(vqIo6<~iU|6rO2zFQ~TTu0@D?MD2vIeJFgtk8ehTUw>RRPFVhS-~e!vZuHYdRhiG-3*A^8Ag^gHYMu<zC6<RXL!Q<qqS3%MANB`{Rj6g4Z40w@z+m%1zz6cC=4Toko9P?Gd3#b@{pLojt_h<Wu6F-YFTvP%kgXlZufL3{A=JW_%Wj~q3NvOR6O9&fuCU3Llx$gTpHOllVAp}z>d%Ajfiv%R^kHE%LeMAQmWKx3d$%4nF!la>KhL8-IefAUQ!RV0Fl}(!f9FTV?U%2$<7~Zwym6)oikJtZ7cc9$cCtuH!IZbb8laAGdm}wKnI_NI5fDr^!z%G}0tM8gdXoGrcKf1@7)Arb?=2FN=W42_wsF>j!!&CT{J@TmE`1LwI&pp%+0eBZI>{C{Y><zzKRrPi@Lc4EpW7SY{-o!XqEf|%HeJB+%6}la1~s2NI!znz0IT2jqh7%1{Y~URO)9Pjx(BE!>6}3E{0)s=!1!k_q7$CiAJ>K0>Q_FgIZ@2l+=b-&Ey5h%5nXrqt=ZC@WC${8Od1yIsbfH*@v(lTG^6&UT~=Z7PQ3r^2%H7Y-{dnrAaUKoV$PYa`+RP@?BlUa8PKCp#0=Z;&(g+;*Kyta>}cT=*GYPfI^WH~9lDf7m$9l!93v(YKsfq1Svu_sfcopKW!go29PkehM#N!$eCT9AII*mcUoBjJ)U$!Vbw^mpHZyR-A+Bqd_L3R<qF`bOZiy>G=Jcyq)tL8R2YTa}$4GEVM~bu{no(C``l5(ZpZTeRD}%qfBrc4nN$N|U+O}wGIJ1PEvm$elfD7cA-18_7xF1MzO7CO*_^S-JY#jPdU=1;&ttihSaHfJP-?=-RX=&P`^!>iiIV4q$8(c^Ty8MY8m#Rml({@t*i~YVI;RI4^<LfKdpna8krGw=d4E<*%nQglQ`;9f_nL}G67O3g;yiEeXq;aQb_5wKU$5<Cw+I6dZ`!AZQzsj?1R;5AS8X%qP4uZg7v`mmoMyS>iJzl5_VN6fVZ4RGdOpa()=<q+*{c+^tNO^0vaASO<3`Vynf*n9`z&zH;8kL2!F1_XW>&GF5hn3rwc&M}v{`-_-%0Jh4;aEmq=c>o01yk53wR$dEe#9g_jL-!9zjbz&#evScbA(iJ8+5<1ve+<-!06wJo^G21SihfL1|`4x>pf~o>2sQjr<;3d(3k1a+vCCyhU%9gB5Q&apfV><;18M&JeFO_bzYYS{sD_eMX^OexM%);m5Ij^Xdi&u2+tw>I_ssKXRrH!Dc-C%x+Xn;uWDSJQ$yW-y7`1kf(!n4C8Dw8h(h(tM8ds~k3?{<m8^40TUp5ni}$!Zg)GzwU*V8a6yuPP4>{9;T(%WE+t{N|SNZ$2(To01_3O@8%KhJ<Ee{!)s3xD%3e+M>ZFUvi*nK2xnR>9>Rq+0dkNjL`Ip)28lWc)e3nhf*P2vOp8TxdYH;Q!YXYmo5lStrO;eFlZHZx-MjqFU<i;`Q9nWa;yHNelV?}I4Fb$*HRtbg$;?_AkhD|w@>GP7EMCt^zPDWZ3dkIOQZZ>dJ>cGi7Xl0}qmAklcrjpGUW7^QYz6J>I&8rmO3jhwE@6%%q#3GxAS9$P#|faQ%u)Z&u5Wm94=2QN@OAqD+Re&OW=M3=d#ycoh{)KvQ_3M%O#fC%TCOLRg7#ZXN!%-~8itRB3|^|~A`Vx#hJusOQW(f{GQDtQ(=tJbt{goSSlmUlw`9#mctd_RT(&crTijk9RRCOHncpw?_9bZw<`Ni-ZaodRuB3a+O_#WY~f>5?H3YKzH%&|kqgyD?4F^@ATFp<cp?Xvla%g<AK4B!(2Z7El3;ybr+3YdBj(A^vTu+{6Iv=)*{4pObYfx~Y$8H&WpMiV2E1mHnW>LQNCokaSGC{$i;t#_4SE5?D{}BPqVk;v|zD=(VlPV|mXNV56iF#qfQ`ien_Luo9wiL;zb_v~Y1ffBF#@zvd-~2A*LhDxpKLp&5z%n%X<AO?nr^m$ZIub;Q&A0Ak<9pq6xd-;r|1ZfzzSyk^fUC#S<6VA'
    b'BE@tvVYLu*Q0VeBoPCF{at%XScwIXHNm+E3wqWA5MarM&6%Y-f&aNG1P__1H2|D$i!n)erDpa*f|Lp{!bInaQ`Z2-97rR@R!VTJ7f}Nz=P16O>M`v_K6*%P5g44cjy+2Tt8p&vLIsMB~VspP&dYno?1-?Ax^JS791pDac@JiN>qzzfX`QgU$}jJ&05^Y5~&7nb@L|tt>gih$C!Y>WRAIS(xhL}Ii@L+V)y<LJ|D94afKl0ormM4hQOUzVX9%=^@{jz-U_UoH%d~QrNqn3!j-2BWAq4&lFm1w%f6gEG(9hunqAJ<5BFYAEL=IELCEOsc&lKh${nF*Js_C?5q0cSsx)=ME&k?<Vg4gw{$8JWCLLBXlW2mGCUwAZ&9$hBvBQ#kWk(juMqQCyaRS*qMt2R4>ukI@bid~xILa+qz9);VD3-i?R#yilg=J=XEG&`g_OI1jVu2yj`mYh=D}CZGL`1h_!ZpJoYxgrQV<8YG#4=q!lp<KIllV$h{l6L+6r&on=EFKAyj?qq3fcfVxaL(s&q_;#@nBD|;ezaMzdxO2xI@zSHh~oW2B+l6q5Z7LepdUAwYR#+xqEopp~GolH6<z`Q3*Rv91yhPkS75vd!GOtvsGG(bpo&oL))KSDtgh3z7@i6NLBy3cNaH3(Lr&o`N0BajHt<oKOONj{YvY{Sn!4AzCT(mp@V`z-_N6Xc|i0Lz+FnQsE{aXZA^MdvTa&@Xk5&)Oc7lEO3gP^`i6Exoc|fqCQ<to#~_smwgQT;=Ed<GMwI4W3>E*ow<F;`Pk0a<fhWJ^+%f1vg&7`yGOCCnUJO{BgI!E>QKPF}RN2BLZ9u>1%#{+nmEv@fLc7z~_do|jpo3ULaQS7LV8}-x{sT(3BynXa+umFP#fNqKL^I;ii(rH4Kl$&pCVP30qgQjej@Wf-aG0^fBv5*?mnT2!W(O8+HM5Nf>mcdxXkJR7%T)MQN?Cq$1)_N{-9dfkKX9dma|XD7U#@rsG<4`@9+#zT&F=G&b#kjeiAQ@)_X^WJX!1~nhIXZ_8kGcfvKpcR^e=CIS?T@1TlWBWHTC({#<MmRbgCT+`ZZd`jkkh|tS4A9P!UkI7Kabz6FCt$VScV}cRIRvIK?!bNlnXm=rD<%kJ>{lQQn<ct|k#E?M?S3k@lU3DFpar)|dI<@(x~z`o?~ZVXzW5IKg(>oaEE)QgU)ipvVAg7Ba&hx{y-`FfQ2s^+m8`J*`b$qh4N}IPjJXLI*QDd}vLWlpM27yZN7!fsf1(cm;UA@hf#dZz?P>E)((%<nHVp0aY4uz!Y1GVm$x1gg1MwDcI@m8SGP+Cw7baX_>jw{AE(29t+}>T1a|F3hCoZq+NTg<|pomA<mKAXHxH=D5&=y>t!x5uzi17n9$dyES`Jp17c9ZMO*i5n(efNDx%A)BTrV3n4-Q-hq~;jcF2c6Vcc!Ua-SPaG!~EB2rU!ZL5i~_KKOa*!%QPU3L0zv$=@}oofG7A3qmd#kvKi(*5eN~Mkdy7EgwoKc|JfWiQ`rb;LhW@%%3mwgH})>;!W-VZIr=2s0&g$l@d`pmTP|=YQ^Z0!NBSVZSTf$g371tJ1|{1GsRrk8-?3I!slrj*kT||X?<>1aaC+uHph!5GLZ&ih{?R~G4jnD?E&2nKvU(0Ig>clmA>bg=0h?SH2Yg>QoU3&@lbEb<t3zSfF*$p#)Mc;US0*HfsH<3O44z|))u|H>$M3x9gRN$sZ5~08FR$0Grl`cu8Fk>^A1x?F)G><3c49W)zLJk)E7B|tKoNofUv}b2!d6&kw=xTb;@yeMma(HbST~)WQx2KU&6vgtzo~EEZt1J#_3BbLnaM}fYo_Cw2ywGr&Awrd$p2D6Y4C1g|!{;VwCU-9Kc>}k;jYmJzoJ>FEcB3afhCS)G{X$B}fZhf3G0hyHgqQTJWhpGW(WKup4oZnY*2XyqavUT5|L<0ZmgN2MrF&S+9=(Hk~cG!k}0bdjo^rb_9c`@sLa0E{i&ledaC%_jZe7@xYZMpyZ{}AtfcH4d^ZR<Myp^JE_<P>8lV11on?)_-{$T=t3o47-jXLqAn;-L~vy8kfak4'
    b'@WM+baNy`wgxM~dTbEW9vuiHc8*EwS)gST}YRp!woe=rm15b0}^8ZLUqt{_8nP;il++sAFDiR&pSV(w(GA~zQ?OJzXr=E&~b5XQ}rw+1?r6#EZ?Qtv^JJDs?;WM+^++B-}89E&HHzIeWyg<ybVN5$+OGh53j*<NSWygy>C3&Vv<75<mO`nkCFkgT{^_EMq!C{p{I{Fy0OWCW6>5WJbxDcQbpyxv8W)4wh>I>KMl)%y4aND5_s%V7F&#(eZHZ8|Bys)oxpGStB{NJ?9t*H>v-)yJXo)~kPWA}kP7?mBkzvl0R!k~lmKhgNI9-F0;-kW}Hq$ixgbSTA7YPAb(g$S3b(noS)h^B4C|2(iHV_Q2{2|sQBjV4<Z`?Br()H;KYmQ#(bh~+eTF*!0fHgInT*j7uB2BeR1>T{{s5f5yVJKR`)NHvg_?E!dB5z<spn{VPG#ZpXN1$kfl#~+8Jhwl4+ANPVo;3YFr0LcxUU`6{?Zh#%`40qQbAVE@fpQNPafn$|k5)!^xj0FH{qf5|`BjUTBj-(jDhXZ$A`8li@kNY;n(K&2bOE#Sdu<-{;qryM8VBlld{?6V+a@gJBq`G&|qB!+L_#vBr&ZKO+Tv6gn1UH^Uk)C|=8L;Y7b$Tdth~~XT?hJ@qNSC9L0ypu>%YdU?uf?n-=a`DdsBKeNO#E&&{sWw9=hZC!+kFla>oxK2Xhito)z?MpqRvF)ZJ^U8#xr*o1$T$nFFSp+6{m8sA_~zyW8jwB6#PvuB-Q+f;e?T96EfRKL^rsAkhBlpBK{k*9EEShMD<}u1DPW00(JI4atC`hSXc+^ALPH}$o3m155JfW)HCC%`>bs<%GtSvs4v)r;c`}}Rw!shS*xBsO^PhR`-1e%^4egu2hR}ZGYRY5vxxmoK{oIS{IQr1Lohxek_ii$3W7|yjpH`kgQc^yHChRVc3;c|TBco&`m0ychL1+5a0Hc67clUzMxCOXV|@j$ikR)F1js5}EM(D1tA3~<dVAUz<x{5aBw3F=BM_;Z>jC=E1M+s{s><5%hmI2{78NAJ9XExFaT;O%=CTz(l%DBtRZm5-MVY(os}*T1QO^_sLQ*{j+)xR4{0U6XX&b;yL2QY)lo28hV>>uPaRbF*kmTDG_5w38v(8;lz2c|Xz}1-fjLk-}V1eUgNIeXsj%VL_D3+9!=BI)1vUakz*CCy>!(?>GIs0(m<tDVKpNV6#WPfH?Gk<KS`?XP>a|kt47_^NPd7uY93OEanH*N0%^cwaXkmz7p;(R}~75SeLq@h3b;}y*h(V(ys60Z5+^ZfTsFo0VEb1-I(r4|vARCp{=MjzL^(w`_WGhc*#t$iMm#Aq{j8(FSH{{GNCp&ct;0DzwZv2`?Vk{TR<4DJ6wFKG#-(De*S&p(ZqccD>qg{Co&eBzEv;mQ%aKZ&o@J;Nm=egCbUw}!F@vfEl^Zp7GB+XpPSLY;bWy?t&&*jT5LILBr8iiK(#b+hzUCai#no5N-~hiR+fB!Sv^!)_98d-;y^0)#L<Jw{oX30-E!BP8(J4KhP8m4#Im={|Btq9=ci=FPA6Q+G_LXBV8F^CyelS7ODjsygURx8)9hz9Ilf%|pFBl$(s*Ro&)~b2sxJ<RFyHfc^A;tB29n?jY<wF{T(WOHmr=+id;`d({>2wQW3r!K_){ePfy7KC_LRqHSH@k?M69m&v1OvO)Wcf@SAPf9LAp82R1<D;(+o%2e-fR${j<J{f(}peKNt8Mq_kWtnjKM?cDyhAjnavRrj4dzukbN5v2XQ3M4!!KCHmsurfv@m?cfte_cnb**VqVJTm81;*E~dl5r4u_BP&t6TRF2X<W!HguKL2lBAI=*U@5R7hMpb4$+(`!!&wV5~qiMntIM0|i(nUcB&Oby8UdJK_k$omh_c)Ia6fZKI0;mfn;(!IGD2mv5a8Mr}zP<}DtZO?`b+x$%YYlEt4PFOh+0i7MPiNf14q4gWdf*~hm3u)uWpL+J-(u^LIXCT3QQY%%(<{k43T3Vq+~4@D<gW?waD2g)I*$WYL0)-A<~2S^2+=88-@g#=qs?MhHJgGvu82d@T+U_C*|2p='
    b'jK!pS^vQfa|i!@~q8c!r*S%>$^l^b0Hp*FCBp8wUJsp0(S>oIn^!A_MijDUarkn&Q%)Zjfbv105+tQrJ=z486BH{19wacmO8Eyl$b)9*wF4Gv(3#=udm2PA64jee@y$3!``GcD}HKX0!QM_nUd>G8kKM&(Nbz%3FF=!K%dnA1&^wSS?#b%<}i5YFsV*H3WEu4u?^5YHw3-E8C3hU5AIh5j_CZCmgHIYM0B9nX%Sau+=1qX&O^m$tY#>ok2P=7SHD7ws38odSMwGzuY_M+fIFN*I@w>Ez=rrj$jfEiFqnsET_4Qr3%6LqTpRfmNKHNhvdYaq%_Y@3<4^EA)kjEAZTSW$zaEEvT@ZV)Nxd#m|0*RwP^kkj3%$!;m&iNt|YtB!o=NYXHd$e9ox8{exO;>`8m(TqdSE9Le=6slXWkGJW$;-<YTz*TQDm%#$zz2b2&)Fx=8wPR<N38R6<eSIrg0%9k2Ts)vQtBSZ=Mfj^kGh5o7oJsFUzyMCPvXx{ud#te(EetyPxG*c3gvQ*VztT6_j?;||b1g(>*UQcG50Nl*^bmmhq`B6=x~bKZ1YM+m-LpoI{0aKXsp6(jXO5JO<I*qVdV$>oZp&6BUDaOs)EU69n^jBe5OCm3h&TS$vl9lmU}L{OpT!(EnyyLhVKgQ1rMwvho!Xi49JFaWqUp^2ejyh~>&iR7Q-ll8SlSJTw#14oefTneg02}3g1HwW%ZlhYpzb0&=)Fd(MX=Z(v1auW}v5wKf%scE32z*lWKix-MnTDHv<d>WRylSpt{u<5l%;itn3pvaz_di{vzIF^YOUWls;;3?T*Vnsz`>8SmE56>{Pti3mZQy^u3%<yTNDKn&@Dg83yv__gsvFL97wRulP+{#<=(s548g$w#{uEKzUlRz-{o8f%RhV{lG?0q*8ZG%62T~H@M$9a;^fkAHizJ03XDJs42G7SB@;T}VnesQblsAoWeZLo{*ya&s3JO$IX#)EXpA$?5L$Osz}DZ-<kX23#~-@323RM<OzAYv=rk+<-<hA%0Kck6fNFT9=|Kbx26pFRnv$+fVr0jb5C4x2W^0Q3Pc``j+SH$xe)vsj)H*i_ST?N}fi?lE^9Jr-w!%DLL6w|gmpk$eKF?mAVCL-BV)>T&K>S;=t)->6`|Y2)r$R4fZLrSE02RtqlkHV~Fk3$(2)1Eb@oZ==;Z2VKUh_;cl!>LBP!1`V{O>iPg8IUSh5hgmI8=6DQTN5wRojcYB_0ITKf$|HJ&TPX~n27pdvKNXN>>f)MR3oSqi#p{3Nu&Z!>hUanD8jQ@lA}-`12T>y>^)kqL<?FHH@U(cyg0wx}8gMl9OkJ8+Dqv?XM2u_yK9H?@?L}3zx5OrZP4vMm%D07*`!Vg_^qEdMXeDkjdQ^ReeMc(0n!W|e!G4$^*gv0{#C7^Ob=|d22Ff8Im5Ng%g%Pf1g8|&_{>iIWR{H=TGR(T}KX>W34nyro%$<EnfVznjyviz)N%lNLFVgBh3H=?zZzQMz9G$5WImCVp2N~M(vD^U-eZM)_9Xlc_zeP1@USB^NZ%jBgc`rznTi|gW2Jut=clbrO`3NP$swAIBa4)H|D|ds5hl-yh7W&7^nX4*&y8Jltl{>P$CT2wZYutE80n4DM^M}Pd!BpJSUjpgpGccrk>IDK+4K-G{rsh_Msu&MGG9V0g9$Iz0+00_Jyj}6I$HDd|EH-}253fAn%7PaE-yCowy%w5<8zNO|ye4FS*?jhZ#ti39YEFxCK;#<xWCR?(5&3|D1cd&TH!U&z*mvFWgU=&y2E!^;H%3^?ZlGuvqw;#)hoe!79Lwa-_pJp9#>$N8IJeYXelYy)W%*Fx9S>>VdjTm3zhe5hxL5J99{CF7<gRy;369CR0?(S*+aciXoqNwYkj0f7hOv8VNN2STlChUkVPL~Ti+!NyeK}l-q5^UJ7H1mAW$L+vN6REFYPTjEaMqlg--t*6O!t&O+>qG$JMK3$r6J>nZay`!Jx_C8e!4&V#$8A%m<Z%q%I&{x5`qBRCcZijsjW9zlsle-1ixw=^b}<Z6;a!sMNhmi>yaLc<~iE<u8WNq(Wr?cS'
    b'+VF-9LeKURHu^vIb*x_4!mJ%SQbWFZrC=H?EhriW7l}xb#VFm3C8PMH!jBze)7(-I|4Gr3MPaumid=c9}||hqt$e&8v#gd3oIuq&ZjvZnxO%`PLA+hLku5V{7R}=F}BiyLJcDybhV!0F^Ad#V?YMS&B!><u?HA>odC#aTlsfm_Nx=(0JjM{AE^rnlkyLx$}i)L;@VHQrbae<E+8t_JUVc}A1EWTcEyi0q>l{ue>7S+uCB!G+`Lqg3`~PKgv_c$F&E|iQ8eZYEFrukySDY7qMxO*CO_53wZR)wi>|ZAN|{dVSES)H(oLcpb0mVXe%>TTEbut5dJl5U6c|Wi2oNk`w~_53T+j54|APyw27)fU3Btfon}~ZK{fX|iJ*3|rb>~T&Y^U1vSR#RasHJ(GI!P|XuiUR2i%xg4;#)r@ON`k&Ix`WkhK#&F&8#c+Zr>oUxCLOc_;cSWP%|E~j;#J<xu^8Jx71B;5W|(LL60FR4)x~Du}$K=6yqu0<1+9hx9Nfqv4R^F7G>2gHF(yzqms}C4w~|ae_D1m@=)Aj-d&#ZLIc_~EhelxABaO#O?9&7;?)Bp&Q~M3I!{&e;_lcXBx0L+7bzc22LN@c$SajpPRujS@F+)E`+K+okS$pcT{A9BdWr`Xx`V^02%d=XI)ao%7};9;(qK80?%eneX+uvtIHRYXRvpGpRJ!@Kh9^W97dI7Rz{D9wT|k|*VqS#;!l9K65qSi1WpM@6LWV_#RjVpAQE`ae1p&@;B~bjL6Y-8wmC$Jf6eWI@$%F=m%AvAoKTLkfx#SGce?{&jK6|T*MzE^~Q)#pyL;t@dc-hF{*cie6V~O-ohb&GZkj1i6j(rn!ySIlN4m&w4#|Zz?TFlhCmw?^t;e;WKDQ#9VoUAAy<sYPN8HxBvlDA?(Swj6va{wVZ7HOj65SHrrym6QYj7(%=y3L18ZKWwP+lnnt`h$YhTRQE0+w;+jtSmA!7hn^6{5s<FKd~(FyVqJZMKcU5$l<s0;f+tOqd9j7jIn6|>ISK&uWB`YWAs5^`Rliasu|~K4~I}$NI<Fafupx$-D3Va4^%<PEkL#+*&Q=N-n_}0u$~%#_^t+Wj4;=UtcnaZ;(an|=&&Q{6z*{tXp}az)F6%_!z`=C2lh+SREfc-1K~U{+A))qktEJ+Cn2ay<ZS;h!e)DPi)nKpF!K0^JUpm5q6~_m1{ITq4+e^&SPd}sRtZ+r;$O+UNn;mmptK<0vqO*k5~6pcVnVI=)|M(Dmsla5=p4l;DQXZ1TFc?`a@vqkuM2Ln*%TKd`jTFdKb!Bj)i)vbGmYG^g0hcg-}k_2wU_ex`S6<YOYUN}cet64LMF}cFN3&=vZFXu#|gny6P`<<`eV?any6}^i4Nl~UW%I!^-s+Al-UiAT2VZ+K6gD=UuhTR`IF%;c&tS*gh(i`dxd7n`)bMHjk!=fC3EwO1WAzwk*rb;Cw)$0DtH76M$Say{XUA$kjp^KdP8F*kRz*>;Kd`ehtN>@$kuLVHT>tKL{-jy)`Os~P*OC#yJ?tmlnr&=e@3uTi&x8!W*7{afUAR)ro>`+b3({*_L8+wGhBz6yuslni*;7NjTbA5;a8MQb`sw%{vVFm0srXgoXKKQksI{&Wd%ZPRN0i44?nqrh>{zhwwBveZK?F?QI2#+czIMtyq7T<iNiK-SR11%;yORJWQWxgnsk~sY}T%YrnSR`7e=y2hl=1II7lzs3kd2|)OT()Fm8gT6gidri`(s%&i8FP;cTP<#xd@x3VLni$U|;~G(ZGF)=;76Ez}kTXBwYpwjRDvEm2Lp{H8RnIp(T#4rI&*>M$qccf!wRT@M;b2uzmpWl~C7Hdm5-@@V6?cXBux0ZqUQx}jpoYrdss6`lgMAhCK-REkUM&KnFYuQ&rsi7<so8!Z<Al+krLbB-wa$Y<V=OgMh9^;;l1>YYkrPvS4Ml=^Nv9R#sYJZJ<>?vL#eX!86K|HNU%Dn!xz7wzE6>gH5B(}T_6`2s<CSQnHY-l^7uFftW9BfBtU4l19}OTgG^VAnI5^b&*x|CQXW3S?G%#NNv0cfzeRFAIIF-TA9$Z8+x'
    b'gZws&=yDs6Qu@jsUQ67HwU%|&h&Z`_IPHqPY1??CEbSJ|hdQLEK06U6qy@OhGXjqsBBQZ>z7OYqWBvgY1h*8;Yt2gBYg0R{)por<?9Hca5<Q$&3MqXt5AF<<$)F8iI?p93}iM5oH{CIg482TN%p7BQp;`Ui`uT|HTQ2xK}e$9zt_7mEk!<v~-+0qm0Mx%|AGvji5jQlT>J}bn#2bXO?y?$QTsLRkiQUsC}8V6=3Dh^=roB1lQAbyX|QNr2nHGJHZ1foT_2@;Obd6_glDPfwrHtb`KEj^N}*UKwDkyc=~!-vNC-@@@%i!S?hZ<LO~(^jox9@20Ovej+T-FmVQ)SMWc{`H@gQSS^onOGqV8MP>Gad)XWR!V3=03Ri5k29_nKS_l0dgFAOFh}(so>5UC0g|_Z!7yr`v^VaUq|58ifgIR73)9q@<T;j{;*bR$IF$Cu)5Lnr?6l!GqSlUT#n(&dC0HjRBVVfNXsj&6xC}%U?`U=Gl@$b*Dz0)&xwa{w5eDhh@v(NNYuhNs?9JO9Cqt9gcdDNw(4ka{n#z;#hPio)h&yp?9cZ)~DaR))R=xj{4qt%)lL@EWS}hBMa@Et}57$y>>}w~5A!DUxs7R<#qbu~?<|jM6IKK|`24E@&??t_H#h7NEi#-?u>K)-!eMA+Kei*T0(`H_JkBL||v4hSUimsh(ZPp1xe4w9;(ey<aS)t%pPqKX(Ko=45pd-NOMp?hMRnQ<L6WyfnP&yOkeu;+gbZLFX58s*vK#(@%DGlrWJ0oI$(F~SBI8jdX@Q!O&sP7}mVfN#4g;aaOc%24_r<76Sz7J{(hc!+Hbg7~yHO4C4gP&=vSGRiz;7Tr$1GtaaEj%mpFL`VrPijV$d5`N-ai~J~tA2gtwY_i>M%!n4;b}1P&E}uW|GOe4>6gM;`;cMk;b4tb+tkl^cA(RDRlZ|%<wo#VqYiQlv#}je<D4Z^K|uIrND@>%Feuv$X}2y`YC4jkIOx?1$YAl?BB4dS17NAsW~x!n?zAm}w?Q4js0{`KJ<Si`=MI!2>Z|F)1%%zu;|>YlFHY{Yz|!8&!mJ1l1b<^-I$b@-0Vy{Cq7^pRb642IZ?-LZLPsG1>C{pmBKT}whc`T`)&;y3ufj5`e{}eq*@9G6ma<HX0B-=D!|c*+<;VP$PQ=O?GI`}3LYKYr__R>@ZbDFJk)#s@3kLpXy>_hU989zft=6>WwY89+q|Bc^_&G64xvh*Th>%J8{1jm8j?1sY>-T2eI=R^IbHATE3;WWz4xN0292#E2@U9?Ths~q|fe&!+hE|Jv^<fE##i@ky`p1pY#f#ck5+BUjPTB&=2=+v0<xjOSs$d7Egq|4v8i8%EFH=nh^!(Q#TCVd(Z7mqIyA>p1vTaMOIQ5MZXzd~FQ#nI?uhET^-~<clx?)&0LQ|oncQ7Tq3seeim*^h%Ku^0Z6%?8$3CAA(G|{z$K=-SVw|YARyVT0;3L2BtY^%J>bkpJQ7sOr&4^T*HOZ1KZnzu4)>{wui{^TUU>~kKhz@@?{G%6pJH9V4c`ei@qdqp^MD8N8TU7LcpZ{MF**Pe9YjIv4>H6aT==r6xA<XA`xw-5H=qhmQ(<5d8Cx!pYPUXL8jl(;o#q^S2aF$shLRB52S+dA_ULC;vJ3vR859&etGG`rRSMEOh=$8lY4_CCNj+o$mTMC)kT4#N`z-wslJ1ZdlPJKV_SMeKJD=n*B0qvaa5#TwdhK`x2#CZK4gJ(i&~Nf5o$2cgigcmf9<nO)>M3RvB2cW8D(X{Xeq_0`HKxxke8uUc%vjpps-bthu(+Q-JtTT9tkj9%!PN7*ID-5Zg7$XACWl+8#9MW|ek*e{U5N4{lsdJ`+jIP=4I=35^|I=bfaI}CD^<mA(wdu?1o2Xy#XN{?xX3lx)f*T%|dW9k{v3Qqf8m^5+8^+2UE7o#0qRs5TPEI~hA7m=-uMj_rEHXApgz@)~v1e0B*>+`asJ!nzP1Fd1>baxDc1p44cR1IPTJvVDZpfl-gD_X_J-BAOT!Aq`WOz#q}xn~9GlpW}Y_P6_(rOl&4Ng(Xc#+vGard(<)eG%kK>Ye-U=n'
    b'slvtd%T_mY5-rSrwla{;3SBHngx}AgO7bDAHJ2P!OEb@QtIv`W{<=XBpKh)N)vEC%os|IIU_zIvO*-x&v{ALHZ1%k)rnICBGmC>;-jI7=_-{1A}jY2+Dh=l@V_lmoe9ZH7a%v7K^=xc)~zr?&f_mrn*6I>`8&4bCnYlL3?`W+cIv!rhjRMYy^$QT>|9`H7ndU__$QY@O&kh6*;Ijr46h22K1>0$%YbDwLQF!RuE;@8m_w&q$bu+$fadGR!U@1sRX!3^KT_RnDFJksQ@4dQnD2%*H&!E#IZMa2+$Tz5^vpCBx}NYJXw!aBE-cf`0aopOKfQ!72n+>kaK}rchbDNPn)&H9Ar0_<F<rd#QzepPvHc`NtH|<V6KnSBz?Q}6Q>3iG`@cm9?BfAAj+EVnTf_GMv8An(DM*E2v7Y7{QTh6FgWR*tnJPqZvb!$T1Ndv9eK<f-&zTFXpe3xvnd}wgOD1V!(4q!4u4TB0<IW=!oV1$r-Cd87XXAyf8-rUWmyl#e@xd?FXn6WpqnAbGJOvsVG{~bIX)ZEIV)O#Ee|z{8{c0Q`8&YF+Kv9F5bdAhm#8hI;@@rA2=Q|v;17ijnYuY|!|-<@PRT2t9{Up<W$a>7Fs#3&RAe7hWdjR?QZo<>g~$>m-cjDN2LB}#(7>xu>Dy|08AsOq?oM8tKBHSVii})bT7JAbGOa-a)}8%VDm~*B2?sAW<qSf|8_d5rmfpsRL<Fm$@tt|Up^aK=i<;3{RVx8;@R>2OJ3DeltVH`fcPF#H+<m5*zQ+t!ttVIC6*O9Cv#^yuzNH;!=*YUSXYpYvNI$iR?=kJDZglr6?wr}WLI9u3p-!$ya7485B$BHf^EM%IrdI;uRF>`sUwnq#ro+(V1v^F}^K8M@fxQxJ+&`YYd&x*FL^nS4UcbKyXYEiy(0{rjLaQV5yD0iTVF4;)I3kn7q#5avjQ3H{OG)d+zTEP%|C&P7Zhdc(uV(qMoqg;{)z@Q}6tp<SP^;BmmZTD0lWVz_SNP6OU$U0X3W#mos@>jzdc*6vnx;oLI8du9C%7?-9LZVA?;i@Zk=9_n3aAu}mNBlM+DbylJ@RNkF5y~nzhlLfvISO_K@{=VzF5qTLBGI(Z@Vh<bEz8Ahctu~(WcV}QZ&cKrBurIlJHz;!(qGMc`IGQ5?n$atT3Z|4Jn(PV;aA*`>J!*E_4;6o5U~6LZx4g=&VF_j*wbwysiral1=oW@&c6KGPQs@;05gTM2g^K(t>ZE@X<6cPLm<I;v2+;w_7m&<R%y;4B{B~?5&&=eTl1DZ|a&ExB_>Y|4<O4s4S*T60>b-*$Jq!`x>^oE%zBut&eCD`9?SUbR~yLQtx)9HVg#HsR^8C(Q%nb^jqHahcpKB)mWK?Z%9b0L5?P->OM)CRX9arPbyx0MKZSzNlk;Ju@rpwU?dn0fFITuT9!g+Kw4xQr@u%=YaMZ1Ts>)HW%PT>yX95|O{6%Etg}RcE7;{iuukO(KC3DGNAgW{oWfjL4?T;29UHTC91<}Sub{_@;}n)C8@+{ll-Gl&knxJpYbkUd2@hOWvmo;E=Lb*j4VEJ)1&mYGlg0ZxO3-yi1Yiyi8ZaNQ4Kj!0UD{and{xo!cQi8N71#BbpxZuiQWn0PiH(g!A5Q()Il`-v*j}jkf8gGKnqh5E&*7!1E_<oCDdW@&_1X6EWz&DyU&-1Q;Kh&t?qybx?RCQhvycaBQ$m4e7wEt<M)d}5TU{>_{-x<LcDmFNS?YnyMail`vGnS`2I7n<H`Qg;HDcQ`w!NdNg9L>1zDLDmTi;q7Xdg}&e9Oa_oI`e}+B7MOu3s!X6O`zLP8Xc~cv?Lsm1B|(f>FSjU2xJYRV~0(_K<&&EtMw@x^xq2%4B*7(S=6}y&-<X2NdJOLjF#E^pyyj*amx9m3+^iahhEtIi9~9FrA*z-j*B@ahp`<&;;7L5tG;o0)RolgI@G*VhT((j6!Xg5>4WmpTsy!=yF!4c$hwYRs`c|R>KFuIe(VfIbaZPS3<kd-9=ocey>lPOa*Reud_;AkqKu<>{mT`=nFd84kT|`21oRlaAmdRJ2I2ha{7OA=^8Qu'
    b'_m8Ap4%%W8qr&N63bhvyh8RJKAi`9dtODHd%pXl=bRq^UeI;ZPn`Zd7-at{{=35kV-SA?fw8-Mt*Oq~+_CB<YVvy(xAWO83H0N{x`R13;te3S=kx46XqVKQ`2dIz{ZPYo7UST=-qg6N1&>p*ije%Ra4aOj`!}oDK(%8!q@AN4{QLXNs$y5xf#QND_w2FGO=@X|ba+IewJ=lk^f6usnmJAm9LsYR|j7=1$p$B)Z)2Ab0Z33kq`&1_g=qIO*DY_!tkyV+F!gXC?Scw3<YqS|O7mYlx=Lpwc_4-@+bVY>kd)r<v95J_z3m_zIe!I<_GMZd_9#KI@)Ch!@TE&Dub!RVxpp5tLauzdi8jOAJ<4rhG;#u5A9(UqDX|dd|ya$LIVAjz>#Aohj7d3;0q{_IRJSWur)<0nyA|+TVW{(yaD77JQ&pktI#1grxbm0r!l3;poQ-!fI&5~*+XoekEb79hjK2+I8H~ySoi_!bR>qX^#keM5pDV4ubX$JB3PK%k)H=eNXEM<||ts`ckO>0bfeVtbZnPDEVKP*%B6pZSb<_~>E+K{!VZdM$1(I(Ca|Jd@4O8bZqkce5jQD8qXL1nA;<xXtFx4>~0=_FC#kSLI1jSX|T7sy|r<<kdjo#$KZ=Dqsb#pPnWi_A(fwK@e7ns!Zc5i=pX5Gj+eg%X91TaCaZIwO8k2jJd@sEAip%=pf;%)<(_lGeW)aCA6y9eisZsYh{oGSlwTha0pRDLLy#*pEN;g)2}dDHs%B<e-o;e$cuFs=m7>3OUflb+3aldpujORvZ$hfO$9oll+~~7LI^OQs{h`@)1Z*eNftJFb0jheRI&bTHFKjZo;cTuFVx+CQmvZ%38Y-u#D*X+LDCBl9-U`YmBCOTkjyi^|zXD)R<zqyOINW=NCJmCyjGmSm<-H9GIeEa~N^SlzITTsy$~P2T183+{txYn{{&qZHP{k8EsU)YJn~%rYizqbx}w9AdJXQZV*^9$Q<uZMvfv6a(~*$iox9j_b4rF>q1HOc%_rTnRi5wy!YAia}yr@CL&c0AZ0Tu#|K?2jL-M|c4UFKk%1XA#`qafK{a)&FX91vZr{%F$FakXYA2X^HH^+rlzqapf4+ym)Y6A@3>_(vYj(nM`-uB<hY)0!xH93_HNZOEs^J23l3MJE&h}ZlJRM7tFSewd#DD1S9&xi|>$^{&o8a6qs{?=2DhFgo;8!YuQ8bdc$gH<onbIwK4{BryRF?3!w>c-mTVFS;?1uG8bmu6JY!gy+*Lt3aSYe;0yx<0?<kJ`mmcmzuAelSW()F=+qc~N$(cyot8+OFKn6gACTh;X3cmBBzS4+fre;cIa0!SeAyNSFn_*M04CE9PJjHp2<^I6_&<LttK4{s)!IVxa9)eQpmYKZy+)bkRAtOR$?>2CA06mZoMN0_Xrf`i17;i4$<q9s9F49?_5zof93WV0kzIwDV6T0x6N{DX`E4$80KV;?Qi(N6$qpsZ7h+9F#eJ2<##b*=Bp@CCZ2<Qh+J7+|b8;5aUNKgxs{8{wbW3hLuN*^?JH6{c5!;24eh_f4bO6lcgQitsE~j$iybF*(Hjp9@iRpL6&f`N^#;?4p@R{ix=7xFWDfBVbsQ5vIaW2!=6>u11rrZYx0^R<TYNmU&f;vCs~2^+0tVZEA99{Bt=>1$TaAiIksBU7P>{2o1jS`l=QL(G$iE(btvV6sJpH8qNR3;Rj6*nM(#obk}!K`4UaBv%QZ;)7(b2tVew~@+#x;yM_`amhRm*EM?O(B8t9&T1ER*+GI7J0QVz8>_jgs&AXsh;iIhSd_jQZym)laRujX~*12Uu6iN7P4Q=&RAD)y@-`SwE;m`(K35lOke<pe)^@GZtYO3&jWAxp|#MEM2s|!N{Yp}8IDi1ME<((Dyt&vsMz~8zx>hp<&TlE!eCmgWv-N{julH&PY8gt1MRY+M-;Hnay^LFVaFWIHCAP}$EgU4+jC+P+Il8@RqiM&KoDX#irX0Z6-bu^9_?8ZgV8~*;VDAo+lGqsixd4NbSunee<c6mgUD&%bG&Kz1ax0`x{$0B4J6>_8~%9(|GxFAmJk5JZAQ0o'
    b'5c44q$*dP<-MTnc+4w~60?zgwLzb-8P^4flgo0&w)0W3np*i(zRVKhqtZ^2p%bwoAoN-<W;!(QtA`RuNC6lovx!GTV8VnUu~~Vvcz(<kH!jYwHAmYI=4#b^AWwRC9}tF0O?ArUGmLd``=v>|Lg`_{q-6SA{D;lKW&oJgt=oTxEg|v(SaxqmP4V$1gtzQ=aBbrYk@-X@CQot$HdFYw3cl@te!?eD_7Hw7T(3Va@&nr1R!+NI3bz!jbGxGBS{qqC?Hr{4sc2yvN?=3yAj9xjB@~j6^7*Jx+>4G~Hp2phYuL+)KtHM|_uveEi#|XA;^H`4_xwF_K^mH$fU(*ZIxx^PRnQXxK{LGIp^rm<*=s*!$hLTX^Vtzcsn@A;fwO9g_$6c$vKgOJ0|vF@{wxP&IbHz%WiCZ?vo64q%bv-+=pBcm&kZqzM*qm~^wCVWWP_v3jNZhqo(}zE}*hu$W$8R6b2x;0HcjQi1vo-|YfT852^&HH2(;ATmqk{qGck0;v6Jf+O~CYHJW59t{FAHiP?`t`XyG84uqRt3d(-l-HM_!w&trwqrjVT|9rJ{^K{z@%xNbU*PxIAusc@H2DYRSQzzqEOtR~J;N+oWVD{~yeI?}PAPNvksRMYYpBdh1iOP`3q7=+$1ZcUEY#{RkJDuh-rsU=UTh}cIdug*-l*IDug*QBjck9Jk|X?f4htpLZhh2S$SI1y@AeilId6kOEX6}Rre0YvaaL!hI_=HJTWZ_wJbPn&3%j(EM|zpz>vfRErf55=I))vrg|l(k@$&jY+Ot*Y)5UAa&+s{p<lqrVzhz@zr&pD2Ir8Zv;0aws(*p7um2wxJH!_>C2o0hjmgtP$TO@kP>m|%z_>mny2`k`yVov)>z34(vl#l^P=zgy~?`)FQ4nGpze5fD>qFs5I`efDd%qrf-wmU7Rt!LR|vxE4j|3{llXr<4~!Q<t_5CgOUVb-cvq)BL(FXvuW5)dPF=T~{8uO&qa?==A5AT)*V%PooynPB%T`d59v=O0xbvjlfIr>H6le}{~oSZ2Sgxq@EV$hUQEkWgh_eVQHRFe);5CdbmZ78AozQFsT#D@!j$Pujte8rQ-C^N=NSaDa!<8-M;w`X=c8e^zI#j$^0q3%<ODHEiqP7rv%tJs&pxl@_kwdM=KU7V|sR<ssaS{FNt4B&u9wi80g}DR)#qp;=G$Rl{rCk7I;Jk5Fw&)%uE2zT6NoluEE((*TO*mHSJ9X=8#R9kw1J?Ku)YGG{=z%j5Co7x{P%MSHvc%oYoVg4>{jL@Q_^jSx2!U(TT*X}t`}iJk29ke7uP>nwIea-aW^^nfE(aU!FL-Bx{~T-8P_=a-D%Jf4u@Q*I!pRC*s@k4=Q!BGE}tTOD#Q4CgTYQY~)EmO_(qOI))W{dxg2n2anzZRYVg+JcOq7WQzgFnu1E{FiS^g^Ck>FOA1dqx5d?(tDM8h8vNO@uomEu?GCF^K>ol4dgy=k$KlilCKoXQOyYMwok(qX|0))pi!s+8mI&-`3n{=h!k(sz-60}XDDGgk=OE4x-nC9pLR$bc0j(`B8k+4_z6%$p|I5qdq%`XfL7AdZ&tC#&<W2%sZpuCjDyxfN*Aur_`y+ZuL>7EQzH&(0kJ>(3jT0z>O(?<!6kQ^((}`BPj*KJIh)!|;8W?o;-;PNklc(Aa<#fd1qa>RNVf9*-b6-t4Xr$bb38gFMNjcFETsYCI$tEjL~Ms=Bd55P52D1g9#^j;6|MzI?2qa>#*r0dzRVjFhvDKHr3d-@-v!tPeR;e9(GXpXl;hUaSfmx`6^B(XL$1kfxWoEs{)rQF)uo!4C9R7jLMqVV9_X6q!nc>}90+gH_ip2<2Ptnk=PtKp`NwR8=x`Z~FH~S;gBmQu-+V6`2*s4<mQTGuIAO7rc#z9lU<;Cfg~UfNd>!2u9W{EKJ`>p$Zu-?poX&<ptYuDUGkd*yCQResmKctEf8HDzpL;L8q5kIP6VVs@fFgm)N-wOrwxx2g-q>c6f)J1@YD*eGd9y?*g;BI2NAVwXK#K*cp86pe3Yg(Ccy%JfBZg}>uK#2$2R@61(~`V@<hM$BtA1$&#'
    b'hBm$or%85V$Gl_xAirl3huB*DikBU>9bo}!3F&7DUTJI1aau!0+RSm!#ODYIVagiLR-ogFkIzk;G0hE5Y=LF;XK{<3BtQTOkp5W+)57i@$Fr#w?I5*1650vj1Uk+?7I!7CbM$+&yuMDKXF={;C?f#j*U;GETMA$0LOKPO7U3!dS4b3h$mjpUGc|?)Ax$AHaL|~)itIR%iIOosp_TV9U7%c$W6VUntEJS*V2#fE<GV2h=i*IM#w={9XvO*0fJW0a4w6(PFfjst?LV74x0f0JG#Pqd?Ve__l#jFyVm_!LiHk$pm`~s)UCJEN2#tTyDuWIK+}+&chl$tiy(Nz`0O*%f+7o9y)p3V<a<D=UPD#}DL*UI@K=H+Gx);DKOWwKwPp#N_1Y}{DBcTci-Ed(WZ1Gaa9wKx2sdr096ySFmqAX}1$fZZqPoL(-z)HFPEz_reu_Xss|^I0hs=yn-sBzE76#FCjt40MB~*xl>5Z_44&1aDPKg0AS$^}I>o)VvX^kXQqfdku|8Q8{1kQT;0tng^btgnwuOL((VAt)lzRz3Rox5^U=N5;*r&pJ3l)0>hjXfab)MEe!JW>DYwW9W&(Xt0%x^xgnk(%Nb=wgV!f~+ld)|V%dMdxzf-zs2Hm(+MIJ<1$YzZ63c-8VEmMK@iQn!AhPvir<#(#tO(WBZk??x#$P?#^bg1^QC3PH1Pfzh+!9^+Vlj<!4GQKhg-2#Ff%^3EIs*`Uz*K_*YFUtBvw=_sUzB9*BY!i{ok6+z3wga5IDMrV>>Psc1e$EUt~j0$NfPO}BipU-l%3tth7>0N?(3f<FBJ#NPpI3Pe_ujpo(G(MSTR5Q}6z0nWvlx9d&f0w>l%WE>FLE$`2v!!>2ckyL`D_x;t+y6;$MY`s4ft}`n+Y@O;4_#CVe6<Hu|roKkhvQL5~*6MOs;lFf~*L3LpZ+Dqk+i%_i^HQMnlzE9*0~nEPx}Yyg7uV#FzrW_Ss9}%UgpRPQEJUFxeDhtV!d&si?D01>K=!B+bDx?jQ>cAvSMuppG>2U4;Xk*!J*WWw<|lUtTw|>eTF|^vj2;gsQtc5S-ik9eor@_9Z+>1EWOxAlY+oLaTqZS0?mU;$t{7TqRGgHJt^3PJo&I=Ubp|Hk@W!0D&?{{Rux3&+;lF>~g)rVuDD%?=kwn$LGO4|kDuO>R;ss=|4JJvPkb$}1<}zH<Ar>cj;JKm}&9SD+)9R6&na3*uJl!x+&YU3cSb;*`)v~_P9HE(|uhprshj|m;Kv~~sV4bgS^8--BxBt#I==)cqScrt$ZyF?7W}zo$m{NNfWR=dH6)z>kvPnf0IG8?^u<U8FJm{!PP5e6?Wk2EWAYllKRu)mri$)vcUqOBC@dNH*oOILdvh~O$&Ll6P=cE~u8;PC;Xb2D6gH<Y)ttq<JoS+!2U|-~$j!qb90XbfZZ<&Z^e26?8bP;+2L83m{fMXZt*qC~H;A+^&82Ua;0`WD-h)bzW7W?exqvmIgbt)y$GWSso&*VZi3Axh^*ULbK#<E;SxF2!8O#~q`6v1>DBTOr!preRm^D(z*C|_IHDX5}~v(=-MTyrXsbnRLr>GTt`$erg*Z&0)ntG+5tkaXJo;JRX%UlO?MHY9K1n3rd!tStcWB4o1fdk6RQGTH6}d?`_WNDCh5<MPg4xyk3;2aj(1Vs6;j)ljX&9xtP5k-I?UwN+MaMc`o7Xsf4sE*u=fxiO=%?wRi%n=C6Rf{hK?jgh`KH%)(w-5$8T2&Aq%pZQtz#JEtHIsd6jdT%8sLbwlm_q*f#3>RYHU5tGSjaYwRZ-Nl%R@&q%I}=Wso*TWZuMtI&ggxnEu@KcK(|EW#yw5f42&b64X77`uVdd{VZ;)Hu0`^d!*BD~z#HS|T1<E`3y^Iw9lVU4X=jR>9%4F9mQxE_8mt|e>pt9Emi(8Q_&!^$E)qYNf1L(D~`IC;3{tbn1K0(RbtDWz){|Mfed*unzEoqmVgO&9YO2>}I0=C<z3H0#bzyC2SW6W5~a(?PHUY>^@A+7miN(KI!VlqzQ#5dYwu~m%BN%EuW)N*co5c4A8y#3)!w}ig~U18h~hc*`'
    b'M>^hC4$tMc>WGxR-n&2|&CH-R7@C?t~ZDQvuV7;HkmR=B!pml)nkxEyRD;u4WPswMfGRaieA?N1<mfU@iBbCU@ssNM7PK{aM2y0+unP>whZ!|@!H0}E5K90$xQ28C%#a`orrq1*oV}F`1g(jAXHSPb3sNME4IV&zY!toe#t-7}yjy6Q<biz!}(41!$8h)&wgwnHIY4*2oB?yDI$_Dz>>`3e!9HV`WZCR~-Hlnb|)}Woz`j_Vv65t$XHHAK5?F##`|A(`onw{HQc@fJ_D1QE$hOmN__Q}tHEAO2`CNLC$YHP_Vm3H|7W$QF;iKIQKCtV`x`)GIh2a}#ib1xUrK%cJwyq^w{?5Vb4EKA8k@C^rxqyhW_64&0>p+`|5hKQV1=cWaJmt&pD&4irHUKrLiAfg$wns;~a{>FYVu2iuihvHKvwy`Uj5Z$KM^}8l-jv9l;D~n7WX$NAbn)&mv+dl>hOiN?hvOLP|g3V@>rng@xu}-h8@YXdo+@P4Ry+XZ|>3dq2FmK}hEv2*{`3HvdxT~B7pLjDUSeK9#vtPsM(=cdl0nk4(y$@5WJ>)+sOi`AOyu0vnJZhwwb$hrBF<*3?WrpvUHir6m(f53r#vtfXa<SG{Z)Lc1iIV=;XyyiPwkAJ?a>CZMu0}P?2!}!JzNW@Z8qGfhpBG3G9Ut6m+IvN{NCnavAqhs#l_O2K0!wIpr=2OxV!UGE??aUPEsHrx{%)lKW!=p=M}+a#1p5>`zLC_-$0ABvK;;VN&(kBcIJoAeFx-<DKbmTE@^(G5;5TJElF_V+9KDQTXQFL!BpHv1kqcp-8rHy7Y6MMpOoHC}cd~1ClpbR5Jj$+W-?_F}F`&-8U7G`4%km$wDpGV0APqcoB-Us82wQ?FPHm^>U|V~ZL_>Ny+R@Bv{UIt6>^W;xlWA!YUdX>c1p-vT(oPr>p}p*HaBe1VItysh)Q4107}u*mzPShgfmH5{8i`fa4ufVMwT$27Lz%zbXg*kIy<$q-@3obZPdmBUm6XV{qmV}8&H$eB!4@)MU2GGsVjTFu>gW7gxFd$sZ$febAA0pVY57WhsCps`TDD|{1M}>O2jWl@)_5qt4S4yjvX=%<_oz3UYx$<2W`-^+qX$-^`;Nc8GM)w9fNObqhPwh+_;l?3xZ=?YMd%X|v<?W@6`$e!9Hnzd^jBxB7UT-@t>v3(m+F`V30M|9urRUYj}AF#(1iz+EY-FXA!J&Dj`r<1tdp7jm$AL#UJu^GDu4Qced6eAU^<7Lo@)}^J4Cyw_x8FMz!02@nE-e3$*s>UplO{mvIdGlwelgBEHJo}Z=kH@PvP)5L3=z!?ERtZ_S@7&yW*h>gTxE~@Y_;<9PpTHOITdez0<5SrI)@A@V3Yqdd%SdjnUSjIoES&IOLo)M$Mb<`O|%b5|>at*+Re4(KU?>x>!&EVfINL6wl0T6x8a&vcZDuvdsxZIC%BK^u)pe<eJHt>X6aeBi}LIk;kY&8UMJaYC?X%<G%K{WE^v#00aHsISTFI6p}i)JO-ehuRb?ZAb61aqzu_Bhl#(bOqs5KTNfE;2{e~QrI0#P4}V?sUll^tQZaQ;nsveCPa0HxxE#G8`mSw#9ru{~1fE2DU0Q^0Sna3fr-~s5X<vzuN`R(Pl@Q0nOj0oA1}CT~GS6!<@f35YjUcgH+uo+rg2St6wLj#w8Oa~<`rYprfS1Aa)QunkpB0KI-n}E{uf{NjBWFpL<ilST8;f$c7c-RJJNsT8e2BE?@5;|$1$Hvr4Yp0>RAWn`1RyF4xLJ^9ljuWh=dQ;`QL=eHI$)$hF^$GTWwbVutj4NsHTh}|q5V`|?vwFjJPzJ|DT%RTWU3rhd}l^@SnDW?xG00{=XAnMtZ^lLG~tZMNox?Zk1iE5F^C5r)U=;jn(R(OY(f!;+w25|&HEU1;*ylm_JNN%?@S&ZDjsxRq(q)f0A5_fts<-i-7|ZbIt3y*K1hp$Q|5}(xa61PC;8@NBVW~T8k4CjtCuMFsx^}@8)rL9kahY$8c0*jL<}7@kIO98)Ox>8*}de8L5ay~sk4EnCQ=RVZnSqQpWDUew-`6;thG<F5='
    b'(#%{5y0@@Eg|$<;8CWGj1l(c`QUTML&MNN_($WfC?YwCLxPPgTGRjp1r-Uqq|AB?2aGOlyb{a-L*}F?$0Dd6}M1qcgh6ytREis1oGh1!!jlVX;uYVZEJ2*3QsRekNl?HV?dUuv|yF2ltESZk!x#yAWpW&!wKy&hf)E`kDrWj`Ql#U+GpSP%rP#JenZqCs#@*Iv6rMF9R$#5f8^O|Uo8MzQnKJg$T$&wy*mK^+N<7QG@50_)LM+%zxR#vdG31#RL8~(Tcc)xN6_25VeaJ6QP`d!M`WRJ4FYDurW+sI(4mghRCrCx71ZTiuml=iy1uLLoYb)y1&x!YKXNF%ylir_w1mMp42TVgi(M9Tp8ccHd+fUEigvkG;9V!VpB=S_`>5{o>&0kZluF2B=kL#rkon6|>5GK2A@&5*0HhmA&_ynzXqei7=KE^@#-5|r>#~#T6~qN0>+&|j(4<zH+w6e+yVLFaZTO0*fsqO_tF8<hXg7#An39Lr)GC>4M{@=cSe4n&>FDLG>8D+!j385upNQeGQ5?R;1d<JiD8(&IP)V<I6(t_PcWR1?wR>Nx_QQr1|9j_St2D`t!v9YQt$D~Bpdvoj8W@;fJGw!-@EQS+sJpeSt6Qo_jV=rJrAhT2&H^%qr6;}l$T`GPzP9O<+2DU#zcbqk>G*Ccgc&@wB7W&k8aN2(&iNuA*C*<jJcGPcQq(EQw9jcjroN#Ky>yY2;`jtY^Dwqa2dg!n?GRxX-W9Tg=6vReW0BtJ`FYoqs%1`XzE$VKH753@6r2EzurNVrIlJQ8zqx0c-D7fKcglW?pgTi7AMaW6QpIzi^f=@F8`AK;bcSS}$E1v!0%qV;)!3`vu=(o0%Tkm^9Y6s>dg$lRfy+N%p$JV3p1CJ(C(a&DM>!zOivj(8Sz8_c-vS;}9yv=q(_!lP*LTzLlKzxTIO4DI8kQ!M=?vJHsoV(fw<&FevC4Uum0=Er05S|IKTvgu^VyX9n!+}O2eaT%VMM4l7Ufwa<q*{#uGtO?(f(I;<5~fQX;W7Qei`D&H&R3F>RDk}OC^Iqh~wYYU9bc@uw_3EEOl`9)2iz(??r`xR2%PZ-}sBOboo+9fb?$&HtRE22phs_vXoxEj%QSQLGgbJPtXEEvj#MncekBbQ{{q&>?8gvVTQ1`mp}_BTB--!qH?F+Ta!4cl|PqKihlc`cmqey7ir;+@&kv_aJnE1;<KZaLjYQfojALtBiQqt73N6hRO3K2$adfqOA^wLo%1bYb)in+rPPv|Vlx7PnjIwL0_RkveeWKiWWF(A5c;bgV?e+8bF5l+e{JObig6V2n3vneh>AhbN^GQo8JGbCFXx5sLkeaBiZ%`yM97!LO$BdbXyc#NLF#ImB*+_4tvBL_0|zzOPHj>e@NX)bBg(rY5ZwJo-iR55a6-=t2OzsYJnTU}jMNoQtLA=Dp!~D{ymjkZAuS_BiIy$38FHGMS*nSbB2+9ddT(jhmzC1HtAJ6<(*Kw=zDv7O2R>w{r$W~wp5@qmTyuSP5C3-pU~vm;#goLr&1(slUp%tU_TT@^^&{}mLEGqy0@UPNz6&~j87>~hRQSPmz*~ZH!06w5W($J715=2kY_?j7vTF)bWcO3yB-J;wKb(&LpeNAIr*^22%c5#QL_fJ3F{l&JSk)^!{eIBtAWDL(w~O1a8{p>MKFbn&{>}WXu1wy&6{RrpwvNb|Lu5wQOBj*FtXikJ<xG(epEli7F$0kK%f5?!O>Y><3cs-EK#n%?&XH58Rax5RP`U-TL6)JW=U~FxwAByH*M(3X)QY~MYomE8#P<Moq16r`EG!F`+D@w-Eb78h?=5@%&9uzXL&+XfU}rUptB5^*KWQ>QSXC<}X&GZiO$^AUgL`~E)II^%ltqTF8{&tBMPE;T&!Q#szsWYmZyM>z=P8NLjdye%6Km?9+iicjOl)W-uYUsiWbwxuEu&Y$Ix9q-(o8(_D&XSBsIa|TJwiogYt}t{()A`>=robGEMjKn)GDI*6&4pYHo6sJ1_;D}wvKJL74!1(4PUCSok@Cjnt}JsZx?}!?xJ1znrGqsu2p8UE0$y02;JNERvLBE'
    b'RDl`KYNb1$3%tyz7sn5v&Zb-LuRmVNc}5(E_;R9`?Lsq4#f;A$g1L@x+G4T#nD*Oizw%LkfQuNls}>^R&{kh!GM0Ma7JV-fks}J~KV+SB9@zoxDwk?HCdZFofk6O<zx?@H`0q#Dx~f}yZiO43Dj(?glASoeV^z@4)?jA3eA)kclrDD(!SSLN$y3!Yivq|8MKUCBa`KU1dCg+7eBU}6(cMrqTNPQt$ked>&o4wJ5FC)swc&CYniK@cVY(fKV$cR%%Qb^5Fv+)F%og0U(&AimD3+Jw_R#a0`B~Na(WXOCJER)stGA-DWf8Lsn6=8(^C9ib6ZBOopuoq61T@kbCM$--xNzXLrXpnFwI|k{so5}7qiqAy0sTnHGrn}*zkxAKox7HgY#|WK)C66tdOOOtV@bjZ=dMn}?}T)GA99En@EQ#v#g8BIc8a=|O(gJ^Wwfp_V|x_NAu0<%IX$!yy8d3Q2EZBF#Oc$Xy4cEB-Hl#ie?qcsp6+HygP(`qZ|SEq=4KSpR(g4`0DUJwdKF>D?@ANh*ll&S6pnss;W<D3`1eYG84qMXwz+ORr4?(4<p=o30cm_V(I^55I;)qeG?EcZQoP|-ku&Af8<liCh2)cy>q2}yL!Gi_6k&_fvw;_+=rdw|XEnDG+Rm@=%`A%>L=&&XlhYfNdZg@+_TUKpj_;#@i8&MT9XFGs;%}~DRh03<+^+3L6x;J@iE?rA5q&sbQ<lr5Cu1Q#X;qh*gV5UoDC)3za+|hUoQA)ipkcRyYc0IQ*Lvr`-jsL~rC&Dn8`s(wO5;^OvB7^VA;W1!y15x;o4C;;q+=1$`2RCWV@NELpLWqbSlrNXd;G7)M^;-wp8BfjQQA4Dv*v95@#{3~BcLf7NOfa8d@YZ2JH5R^=uu0zsO~7ui3aVfQ2`#Hl-ZLowNWUAFcaRc$C@2xD{Ez!zQ%{lXgujQ-+(QV(9!-fJIZ;SQCRAf!;51-iP6!~EjWB)+P1lp>wX(oPHFOF?>m{zfg!`KF;miSw4-qsu!iArTvS^_r&9QQ5W5lFCpxc=auoX<XEpEEh2CeDHc(x!-0<?_!$gl={+2{Ge?OqzrsJqg&=UutclqK&nS_ZeOVaj0pGVv{DHMwqn=;g1Z5%XGxFPemlLzQNl?D4+SYmCNB9o(+hr!vv*;#BxTde~xHbYh(xXLC;pOnHB7yYU!F#t?eEbL!z?=d>g#(t>_E_zuc%bVwovhL`4Sh@oAxJc#_Ai`#U+>vBb)mGB69pyMcPRaKrq~2^_z_jYN!z1=u_x(z~dUW$-Nv`G+_txaz!`S>1y7a@h0|iRcGrRRda?Yv1_;OX2ztHRRf=z6ZkR!&&3pYvx9Jo!}LBOfVNE}sZ^eo%~7YHVAv1+A8P;E1Gcy!`HyV-6mZ@NU36g^^BQnBQfk<r*_66Lsd5X-K53Mk-+#oJkR3~}!0iNfpT{mJzz-KQNA3Sby>{#=)V_8=joNg@DdDLM$Nqx>Q%G2d7sGak4iq^%KTJ0h%Kl)@n;E@DPQ)mz}$fO`8DEpW|~wpdlq*1HM_-E~j_w~T6W){cWWIOEkQ(b)E=U;;@8T?~xURCI1y5`g+r4dSB6`mdw_%LU5^TO-;w1Oxp@)dGutpRgH(RRz_YZGnFCzTm6{QPJlE>`mUZ(u@ZfUBSbJ=iLsKm9oy)b&<3)EIoN{GS{f%3l*nNoBp3IRx%^(drW(d+95aVHv9RO>sPokTE$4IG<0)A_1mn@Dzxr^u6g@d6URD!go~h#wSZkfB?k5{6DEnmA(bbgHK&7LlfngZV^gClcbkkOSv{;1Z&O_z_QpB-g3jiC0Q`lxiUryYo6KhWE5q31rWopBgkMcATd%VzEfHC#nTmN6Q{t%m0O*qk&|r)wh);h5Yp4pG&=;b5CqAoWZ_}J-H%z-!%H8Zv>m6P>X~~rYeWtmRiSE>QTyDMr5Bbn=8}6fR{RapIF8vR}Vm!n6d+N<POt$B&fWEgJu%^v^ThtxRN>8C3SBs$X2-BJ92o2uL>N4ILAKlZT$45jk=urcePY%gEDJ|-XBlklWwobN93!*bz<9d$<Yr?<;rAM%m#oqRRNER'
    b'*l>^chJ?-b~-j1nDGPh%Z(=n62nV2VW0RW;9A?RJrVMW9!n7#_(o)lC{zYiEkWlW-p#$RdPh&NGs09hnPSZmw}i;&0cIU*kl@_plGsX8S&x5*gpO<r0U`nO;rG$G#do9-?@xLmmwa81nV^z!HnOta|Wq?HfANahVoyh|R%tdq~sU2?1X1ZA-VysmW-DJ_I?(9a++~|6F@OlzQy5!Oor>o0MFj(nA^HrzU!VQ3crcQuTSJ*CheQl~wOiR{&J6E$MZJYhu1Dno>b?emQy4y50sZ1~TWexQIwB^%ZI?A`IZu4Cy-ScVa&fo$V+Ce(0D?_AACqDI3E{d;5#4JR5ZsPyh#9>gAh`4_LCpZj`Vo6u|dr$ZgD9PO_3RLkSww4M)C_v1Uny6&mTgFNfrzZ&qVbbYWo{eZJLyu`~zMPzI2p<K<_%qMr8sfS3DEQS<*tduCnkRH3;(G7Ci#G>KI?PL_Vx_)~BdBf{Y~B}1pzBm5WB_Nq#^g^E^LZJs13EmQ=_tW!B5%osf2(ojM$3C@cp=Y}zSS3Z!_2ee+D-a;IotRJ<v1U^w!+xR@b{81_g3vT4Du*YX9$yjB|RX9^$ILP|h4@`<g?O==dWhc~%`rR<?_e$d{q&aGeD|qzj@d<6qoE&q-1Xy9mjr{p6*Fd~q!C4(>%D<{?Hb#HGa$+Eo6O(=mu$3P5@{*O#ZnNGz<rz%Y?rEYe?D#VfFOm|rd`(!*_@Bb3FxVbRkiab2uhYx~7)dC@qE@iQiP_7AM*N-|O}0awr5jadqh8jjK5gclIiA&jwELw{Q}&6hQC*xja9ivW=&|6@UTub-8n_Qf8|SkD6}dD}<yM&f7<I~2{E~;lQoOw~(Wi%<<_zqP%j+1jOH->wCrR#2*1!EXc-0G~Prl_6We?=vF90wYiZ;X7&FY4Xd2Hynq#)qCC~t+H_J#rmn`T`Rr}Cj8O8+c6y3@`={@%})J+lHr$>Tq*N_@Xc00m#142Sz{{0~4=(Sk2dLwVB;*-|dy9rB3EihE}A12<8rcvU*<m@j23EvT^uqy}{-)(i=yx&7YxpK6oLMqYP)I@eO4rTmeqGVVK@=MX&Ac$J%z{>}Q$E_{VPH<B(Y3ZMi(TX_gAHoH@+7*x=PL700)0)UOOM?N4wP?KlaREEfNQ0!3}`V6CM-V_*u+F%L&Hj2PF%waD=Uas@W9C2>=*HcZ={e&`kWh21B5jqMPNfUQd!lU{0Abdm=8hG#{N}q%$YY#{cW?z>=;WznZq<ZuE1v_rN9!w670U2)K+CR|utjPmsn8DG_b9W26aHgb`8xh!pm3G+bG!sO*kX4G;#cvhKT9HhN5qEKOLYe5g&0CW+%n~N2gxO>pU`PE|G@m!zECx`Qvls`>1;8-H6b#H8E%3H=`ibvVb}6ej-;iS<J7gP_Iag=JoiahRGqx+rK}9Qn{=8WLL;WY47Q}Ev%bh>-C~jGJhT2mLMa_I*a`bD2xAf6ZJ}v*$s<`j$I6ntk0ojhQ#8BsazC+OWei_Ikv<NT9adPNW{n9mK9~GQ#3Xk2V<Jkx-wNQJNGu@<SUn}vvcsA%m@j<QyNA~4yy%n-z+V3W}F#146N{t9JBcH0qUHia$o-?b2$R;h)kOdYwvDSq3HUe_sn?*oaYY+tlOg(TvP#ArbpsVAU%ETa8^0+XEYdxFks-GZt3qxO4+9$Y7Q_2f%%SOYHPqWq1Nr$Oti24+@z928L%Bx3yg8ejT<A`cy&wPpu`5`I%l)Q_+B>c)kjKuKRd!)3)a@Fyq7t_#ikA}(off4jm+E8*sCx^3Ih9-iHH!U0+1!mOiA%}NVPSaQTvd0CsE@)6g*n*EQPH|T;Z)2Ui)%GGC0+i*D3f5O0CxgyYHtkB-S0<52zgThh)=<XfAf%B>C5>IF5|xQznv#gZ+`Oo`v|MQ$c<)Ctb5BZ9!}lztFMqCyZCrX6c(ok;n*;5IFT-4#8)UCIgV>H{i(ipr*l#)d=E4r1q8gM&>_Zqcgmi3};<9*xJ5tuC$YP8aIhms4j+zS?p*(Ojg(cK+y)WpRUPJ4^$3goy7JYQi(2tClGM@D-Oa%P>yfzdF0|QNu='
    b'9gJNQ8|>F2MxwCe^2rFM8O~E7v4~+8amrb9H2?fVUGQ4>7RV+wtQZKHES5p0+!*&GupOIk(-Rnv(bWj*~zIos0XW~%SF<(CQ>vnrvs}bhVtVs&qRta0^zbDN6i-)jN*f`s$9((OrXo~GFx(hBPf-p3<8UhK<{Lw8+&_CausH1y>;!1H+5f~?PH&qR@s}A&zkW(bDckhP8v`vw@*6AI(bbk*)*bKz<fNO6g5bx;X^>m&?JkeK}JsoEp;o=4^fcQj^c>%?M!BFl^AQckE#HDY(v`v`y1c(GthRe-REJ$GXWIG-<LF47+!A{`M0VHX!ERPI44@nzOAi*owS3dat<?wKII>}dCBn}1_~^{UX`Jn(<5gA?(WkTvA2*#Xad`L4C6i|osBGPQ>SR3+rIV8;6DPGGf8j0dEaR`KI~18#C>LuvvGd6$Z1a0=6LywDU(ra3*K1%y$aRg#3P0&@p5f4tf)LmDo126kP^Pe%9C#k!&040V+|I;YK>Nfx)97RG;A%J=QW4g9!ma4xH(fr13Of;QHONq)lBmu;JfBN+}f%2<NMGR8z$T%<Gji_f?yWdXPb%igIo_QufOK_phMLRc1BUE3qt_QUddanTE~qlYg9_c<<VAAsQQL>Ztj_v*=ZL&FqKN6W96#LIqdZM_~o7;hJs9KRLb{7Fl4`eLX*!~pwyp+Bfo{b7R7Mr$E#7fKj6y;Qg-%N2;v$sw0xapq$~pabt$fEQ?{nK!Ht1RYc*L}?!SN+sa0_%f?PER^I&t-r()+zc1t{%;}KtC>K&Tgoiyyz-`CsuBY0!E|1Qi&dV4l;E@@|ZlC`}lfA&fU@L-hrit9{x#HkH3IeN^|;y9CbQmL1@HN7%-6g9fx%<t;CNWMCOmU%&l2hu3nZf@A=eGbMx)-lOhd2gIdSx@}2J*@sM_HmY0<4S?%Xwi0hxS8B1M0L&g1<F~B66mT;s4P&!m8yAp#*_3w!+lXCJcEhGHqY!$E97tBZCSHaP#?ITfy0O^Of<J9vE|bpki1>IA1fnYwt`{^4_hk9{K;!ed@6Ya<Zn@vkfXV~9fP>RcqHh=odmar!XN~-0ktE&(171~kd^@1ZN3x8400ik&Ir6Y*kF8Dj6<xfneiPiNiyPLS~pcKqBMS<u2!XL>SETf9PO56eLShQ)<+Y)Fh&+s%;~kb|CIm^mYHdJ)lHTTPF#s~fp;rZM;Jd{f8gF{{?Ko{v3D|fzHg)(%(s5pDW`lSKjIcVdE~nzgIxw`OZh)+hp|R1S|)OTLP6QjHBs`A0>G1tglo_TuS%{Ar#8izEp5aW11-?$N*qu%B-0A2WY1c!63u7uwz!@tpMzNi!edjvCcV&YeTh1<ji(c|`_%P;Ju_P_ehwp*c7C>tN|N=n7F#aF^GGrlml#(yM0><wDJG+>U^SfdYEDP!D5<U%h_{HEg=Cj`8h#g1$YtbwUcd$7gXk^r&M;3i5b|FS6K1aqID$_>fQvb&W)`fYN&!rqWG_uOZapVBD$^ijz|5q^*&Q-+;*uTH6~2BQ;=YFW(E%eqwBBc?e?}%tEhnC;T{^i;&D@A`tCI-zsh4L0$Opa=xX^o_xi;>8%8sfDVDT%GAdRdq*h(qExQ?Grq&p+QEuGZkiZoe#RZu(0H_Wro7XNuyQD%+~rCF=7O(1a5FD8<s?ffJWah<n3r=^rmqygM1IKsoMCd9^E2>3><y#L3D`X|HE%cu+NM{N#Nws#<~fOth80A~d|a<TRj8c38z=Cds((6=PB*X3M7q*C)%e#g}j6S&d|1G{!Uhf(6}FGeRC1F96df2r8}P*gu2?i77qSSRL6zJbs0hoSzn>L_(DQxU!dGj-bRA=n2utEmpEm!RgC@w4qqRp%iRdF4@ZXZCE6*o}k22mLhmqD*{EGF1jbF(dbVJe7>XPA=elLAS#qu@duAd7yiVhD@u-Q1@-5yVkN!CNY^6A-4)3E6=+>(GWTTQ4LrsJv@4;eL4`GFIdGMh+Doq+d`sO&ku)r<~{W@NG9joK>?4Wrr7Od;?D}^<sMHN^lnw--H&J-&(Dgf$sL28d(+Mj>3px1R_r<KcGP{Ld)27^HaXb'
    b'QWr87Ou8u2&!Yo!U?)NLEaG$*5Z>e|+xHX$tTh3{K+@{zuCQs|42bM%L%oqMSrB|f^8&GJG2Y^<HN9B+&F?{;Y@0`7Tph1rHcRMapyVL>KY?BROV2i>e*uFs!yh4BMal<Tnd0wwBvkRHI(gn7SFg^NExM!H2UiC;*Q1E=$JLI*WORPo#b2}Y=H47{y?5X|AMGq8rjChPC2|}^>B!nmDpP+2B-P0%%M$d43>bc!rs4F^YQ^U0>z6M>dzxjiHK0{QX`b*-5x`2{r$t%jsHF>1rkZ}v1qQiP#ux75pWI3L~j4Ifa<Olx499~;=PT>-A)8Gn=2t9ILu>s;KGu`i~0{5tdmZx?KLlT83m5R)__&rEcvV`&;bW8JKzbgKM&-9|#x3Vgx6f9kg`LSooJmqrFmJ-)W?%r_Pz>IX$^L&(B{E^;kcZ!fC_5ku2a~HBA>Misd1vpNOxAZKYBmN-8x})5jS<d<b(HST^4uMc|*`n<WQF}u@IJKz{Fk3<kkrjJw+zO1-KQH~^$e@r;F1y~sYIt(vnqY;rn*G3@ZUW=4kcA|Hx%|(E{pxCEFjV1Yxkf(yY?%G8lbvakbSs)D%yi5xvLdT4KM<$y*<@!&IK1FA6Azt(9k^Egfo!}>ZC|L|Sa0IOgkGv_9lx#6uh;9~8u?#{e3~?n5RGuH#++J34Py$qJ*eo9NhH-DT#GK;S~NU^ACmLpH4%#S8vHLOs4_(#5+p=<vh*slWbAEtN!^zX7Yf(oGX!T{e^NI>iP@&n*@#buW0>|pxb$g6%~kW|3JwJ)i(U2Gyb2-oC0--L&Kx-*8z!-%k<D(YVunwDV@DiP9js$^PxqQEaOVU1*iR-cAIJHpIv#4C&DSG6F6@@TJs>mR*`eyfiv{~2nFLv!RB|9xUR#4tb{H&e+U)vUW+<cuq+%~5t}bi?)P`82iMl5$s*n{=eLr>fVV4D1EOT*WY~scR?yx!}v3A}5v7U>c%CyhKX63e`2@s@lPeB7R3=n?KYp;rc?%dvFZ}Y%jh}Doe`Fi~&bv%qVw{=coflOVZ!gJm+N#pqmQRU;K+LOv0txa!Cub$GKdyB>$I^v7j*3l$pD?-hu2t1R__y&Ke>^X#@@Wx!>3JhYD90xP-5KP0pUEr=rqEe`l1GHYow!%aaSo%o!l&;)@L!K9QHB;!=3xw)D>hkP*VR$I_FZXm^w3IEmRee#wF{`(Pof<D_D$=xck40(xDRmrya(5rNghq~0C5k*`N;=S<j$+0lQR29W)QA|%XP-G0YE381FB-^?#tl3lgHZ;*S&l(!SL<<*wp|)<CfsZjdyi)$g9EPq1kD--vx;8NZlv+0o$-V-`b|87NY&mJ1#h9_^^T)hrq7udEiEG0qQH)Dj`g!A@lZ(X+ATqTF#R#`2AI89?okur_1ha!nc3(@8w$qj2Ha!LbY34#{T7VJA&qc3|24~tT&B66q8hnF))bMnD}JK{cSrErw*(L4<&w`)LRnyA_$<;ncoEXwx8^JCf3rqFbI`Xc<Zqx2Xs)H+kWa8??(mJ;FE+V8{A$08&HMj(?(x*wOGb=8KOJ0WVW<<Mzln*4a#t#xd%0yrm=Z?Xml#}S`7_kRQywA+!S*qhNTND6w_i;`(UY{Isd=#I9HjgL+DlF9cAn^_PzV)Bgkq}%0Kzo@l(@s)K*_%-aTDQ2Uoh$|VGI>g_@aUw-_ktt$}L0wZL&XaueMB<S75xAl`GuMBVY4$4p9|p3)|?Zt$z8O$R9qvU~Af@VP>a=R!|u>Vx4DhW)q=^2kOjDMn$ttY_LS1>svK~WQa2;zP6rh5TCD@?>zK1Vlu?jwU5Zblw-TgYPX$nc8Jg;_$kz}?o$;8eL)_)XaE)h>h3pYBK(itjW&%llgt>cx9>wrOw+b??#s0q>(XRuft$ns5qkJBp|sxR_0p*!UDuui3OP5;US;at0)o)bz?T`D+kzrfjCS~uI$iT~2jv&)xGnHt95({Wx=%iFUpkAQm<-c@m=L{hp)cVO79UX|a!*$_?@rkZ$$~el(nyxGh3QX+icNn()6f6O?*BLyMd8vcEZB9F0u>ks|G7rtd65Y`;wrJL^C'
    b'khNfDK5#ZfyW4MJ26pMAd!2%0ZCOxj>0umAl7fYtTKzo`H{-<SB54CobBhYZ3-R|4K2*Z=k6>M@=_^&I(3L3@K6almaZ|;@3Nn_Y|HKyJQj0hekvyv@*Hw+K0qoX98wylV0FI@!RtT7!8MYG01!e&yW%VejoJ%P>rLYXfAUuXKl|OwvquFkHGDrrN%4c+Bu`q-ALjND=X?9@`vyclrRqZqP660li*3<PdyRHykJCfh2ZkL&C^@1Ng^<iOowxZJf=>>q1xB$I#3L)Kf74Dgr*&69L(a97%E67{vr>WI8GIB^r69?IJSBQfd#?Eja7(=ePfVT{>Xv@gc4K_`>M2=1e+habhwWqvqeB!$t60LQUa!m&cA}E1`vUYKy#NLZ+hS8tT$2W%tPvnBTXp`SV+gVZ3&>;qd*{a2nw>Vc=+WJZLw@X_pfVbJ{XX+N<qi!P`BVj!zmDY>9;f0`EGU_e)nXcS1B1Oftd=A`J~ssDsJq4p1tZQ6(U^B|MD*g0YsidJkCW!GAJpq*Fs#*)y`q>;|T^a%)R1{D)dR5$9vEwtGFUB$2SNpU3tgtw9}TN*<OT_2EiFzn>)dHyDT4pKnx+GXLB-6Vr4t0;58f&`Hu1oG7+^FfY!t(?esxsG;k|VM7?h$aV1rY%kqTip$y%1^TlH_O1GqEs~}{qM-4tdj7bW?QYo%B%t*aRuR2(7`Nf+Awtab4Ah_Dizf!`Om9+NjE)e?Lo2832`xK@YsV_1(W<&0oM+mFf1;)bkousnpyv5ctknJmOMz?jhafwT4QjG6)b|4pWS6uVW_I$9d*H=QrS6SG7w5tt6H^@U<t-gGHQ7?z&<$L#Yz*zw&d5#Qx4)Clca9HLsHN>Z5z*zuw4eT8Pp&5NRpN)kJkw5l7YZtiu++qM<G04#~M5Eeim@m7!m}Bx9r!OD}M8C@+?oW$dObiTLsuTiZ**mf^P#d3hK6U?z-NWyFC*J*13Vk6UlY^Cy52l>@buE$2f3`uE#j-b}SdAJSFz$k@w{c!b7UZ~ppGPt>nj!c_l+WBx^moN;U~}eA%Urp+>2oV%Zj@27(A)YevZ8m2qBeHlLA+jd-8*->btEy}Na?mqxMER=vkdrFKGd342orG)Qz`2nLH5<o4BMXUIB<zIb?^$yxZaF|?kI!;mDypqL=JsSlvoQkb)ASH;4m3dS0|tH3#jy8_(Fh%D*6NU`p{9N{A3YKN{nkiu-TNiH$ZYrmmE3}$OudWNy)ajGc^fW#Gm5q$QClO?MX+60L2Y{=fksC1`ak-vfteyoI$Z(z)k0m{pOGvRG|AjWH@b*-`YjFnyzh4!>pa{M3U?PDdMqAi^>+$=z|tx?IQEVU)fd^vCe}!om`MoA>`fJ9Y#JJ<H^~nSEE&3$kT<BxSmS_Z!Jb#ZFd@pAp2U|)z#^zBI6YeMYCedabzF6@&MQ=j6?=O7{KPVsPB?kmw5r4-oR>=rhTIO6-&89&E8-AUD26yqg+soZv$-Tsogan6{dQzHH2xW(Mh73j#{i)-eId*5b;|<y_4uxDCxWu8f>Z0yG)PU{7geB5gv(4GBp5j5!c&CyOv76gYHY7v_I6xweemyd3piIGU|FdhY&KO#-C{+^m>zbRvzz>f;xbFW>4s4PEunwW#~A>J%$<VCPfp+LUYE&bL8tqldrEa`@F(=7*YGpP)jCz#d@x4ahqYUg)e^y3uF^X%G<^qm##uzQ#4CH3%Fm~)tk`;M`&pHYxf^j-+JL?{iWLabvYI0#wJP^)Dy9(os?vbGs;@8cOHL)EOe#{y7jRK3K*O$)li$mGhI<Zp(Q1;bR?@lc{`1UIW%5kY@kWZCItj)yS-*ah-8oiBKs|BEcd=fz}`9hO(qe39|~oAJPx*8yZ={DXV!)RX4VgB4fKb6jr_g;eBV1Th6TW`TGaN4pDVI0mPx@xVI=LG9_uYY%K`~aFjyN=c=w|20Nj&z<Iba>1YxBxu-h1cSyo3#2k3Es?7tf!)@C;;j6r#`K!5h}FU%o<wwcu;b1hW`!LTf^8?i-0>2iPwJEMjL5n!i+z-oah7WyR6Dse3b%JvY{o#Ds*oED=%2)$>1'
    b'JW*)fJ`Z9w7qBkXEsF`<Ff{s9J=u4MxleYvO+-AMd8uVi?CY05dTxE+(AUBx51{3A_qO_6t-vgatO$e?yL_j15#YX_8emJ{g4p6a$B;@OIBv4tV6~Enz#xFqWeVJ%scSuD_;qfKqaFB?wFLXuV?!Gb5Iz0vOh0EVezP<8DFaaKERNHv1dAC`!eG$ulN12E&4(n4_47pn?g<gkGG}^`9nltokuKeiYUUziQ1mRy>9W*_MUSzw5vnacBg?1AviQbx!QlOym&ZTy9Aym*@1bBX>ZVJ5zysLzaNvCsKkAOe<y70T$7PW-?_w)X7y)?9>3B{YuyTN!Uw-|D1CH?yTWy(jjh(;;I4es6XEA9|1Sp*}Gms7tW$B@l*M1xXF>)%Zhi$CXRLRW#1SYL@T?IPWtfYe)$pIsfBqPCWnBa?nN#|NrY{C>M*U+nzhR?FPz&jge$h=KStX?&RyOG{}71!QpV})R`VlH~;vKTuJ(>4=<+V@{e%XpT^P^+Si2z(r<$d<}m$vwjs&*hBo%QAv#Dh9TX_+Is{ReFIr7H6S=o{0kJUPwpft$oxL?`0tpSI?$Pn9<E^TU+oBKl7&y=~KEn)mdICGk_O0X>jm~9T_N8YsjIQhWhd6dB;o-fJV&V84<rmoiDFA1D5CB1$<nSoz1t}-6evjL8-DQ5$}D>to`fh0>e8X99NbRKsd2!r}l~aRHuSLqlv*}czC7it_u(Suc3JTQhp{soku+`gfyw<)BE(#G=8aDYw23R)gZin?`~@i8uuGU<<4da=57te(F2&+2aps=F{<H}fdC{umh#hd%QXJWKCWJhTuHZ29j5gHu|Jrc8fHYqzQ~cy(!#)%FzNIvf&5~H{&5lMIr}eVN*r7#XLKi56qHJJh9X%Jx+-t;qvAyiE@4vVfU~d&z&50iDn=ty+8UWCf?{dW_Gf*eIkdaKXv@0|T%<3-$}W8}ClxAqc1J-(%*x-KQ0k)-S}Er3d+X5mD?ajKFB<?qB<Iqwi*9Tp;;T|x$?1JX2u3ywG#QDGr2uhS*5&1Q_85e=*z)kYZ~NK=E{eHoDo2qbHuDYv9sgppMH3#k+$;xO{)CP&;(_+DOQn7%SA5iw(8Ef*#tPieKB35Iz~N9@<EdwZ?ER^zHCc?5Tp6MRd7y=qchuyqMX(z-2KrKo(=XG_xwQB5zTkc!Uj6Rl()S_$BDx%&efg<~nFNxPlIxtwPASdQ7sl1H$yP1Yi8HK^ZKR>h-E&jS&C>{l6z3<++gqQC)iaq*GF3u;MUea~u%W42EOt=?<sKt$=ymgrw~2GBVd5f7Bnp>OjqJ`9O0J>H1>EG&ramzYAgHAHN4a>Q4d{b)l#LZwn&`^SN8j`(L%K?<*-L)9JP}zB$|RWhiFaqa9j0B}^Ir>Eu^`uje$_k&-2FZ_9Kzc>E_^AvSbVuFvljf5l8PM{k4_nLy(qvh^mE9Cso4`Go{fRfg5~SLonJ9LMj>^n8+~3wgygg)D4Q|db{6U8g>Pz-hHK+_Tkr;zw$}zwxPRAb&}1CS{@GZn_T++<lFpz1f~lW?kh~3gVDt9l<Vb#LO2eHQ*<*rj{_)jLn+m(4n$71ofgY+eaCKA8E;dg{EO>;!avM1Dap-U`Gs@E?%A%B$vnxt1niO##^x`BbhSr^tI!qH=D&Z8hc965x_3d=Jb-)&*sUIp0lA>rAb_p#sgq*_Y-f1MT8UIMF8s$$w#U(>B7^{pBa^5h(4W&&&pX~#qJXs+VAPVsb@ogsqD=>A;9Rsa@8Dm8g#LI9ob7Hu_1a{BozPVqeKv9mD*qK@ETx*(rz^JQ^T=)|uBX}Sifw%Ys)<wL8BO7yF979ppU2pK{xTmB_axI80N@0Zu_EYJ=VC?kHaAX|4eiPW^;5ks2LaJQg@5uO1X~WWYj|h2oVk|*&*Nn(0P29m*B>DXZIh6XG2>)nW6v{EUkG|C<5yX_v(j*!$;?VcGalt<~54&PGc6q3lIn-Evy!+Zz*GQGp=}?|Ei#qM(^6tBw%G~J1*Ye=v+&kdEJAd5EbEWpfiA2Ztur1zSNd^0K))^yA%nextGm4@e>Y<eAcUPPeK7_!8613'
    b'<r2uzepU6_%-k8HT7N{D{dc>qMqyA+|3-xz~IMhK^kv?*JV`em;g&FD}3l;++<@uivM(XZ;b7(f1xH~GHGUH7`T!=cgfho{T)(l)yDI04aDPUEeO#Pg9rmZGrdbY|Kv=-vLNcmgn=p|YMha}>-5M$#SP-}>d8G(#?G)(qAJh6l-ZVk`b6gufOA9kfmF_-Zn9=A{EUSPwZ&>QNB@UqiPiZvX$51+*k1+ExJzsxw7XEq5J@Ei;^ifG9wX4JfNeeb$c_#P;Zy65z@N9cr_ave{5OCo4F@aS}#R2)(qU17o+K;zjPb0>0e=)ecYhOYrP+DPdkU&$pj2j(%UKvP%HqXLB`q<_czHxTRbfiUlB7|8g2w^Z@a1##(BJln%`dEVMj0GYrdcsUAN8FN<UD9dv?6E|V;JjxtMMH{XKLIlB7(xKC<<{91JpJ<2RA_O3Tav&E3U5_Cy4AW8h9JOTi;y|+D<bi>us^l?bT(RJ5eIX2)GH|4&bbw&S#BP7w(i^QW&&(0A_I*!(I@iGRr`AoSkCEn_mBjXpd$Ki7j!vE}a<?#Wh=w0#zhi6o)q3sum;K;vrgX&-%?h9(tD6&f{5yp!K-A@3XCGQT6E(;2jkXK8+QD?#NW&jlQ5x;il63sx-rF^udQYL)ZCr8h}GJ1(Rc`|&b?gv?PN8}37fR3SAtoD{M1SR6PM6N?MD9I+4L~3BnvNc&y`aL#V&PXGTbgX{*ew68T#g1S1Z+~bqG{eaaZpBr*0^Lyz)IJQR+GduzaqDYt@+#*F$vs*n%fMA#X%G=JgVoYE0Swq)avxmvU_Ft!O;WG%KdWE5d5|KhWs84K>QiK(V(osl#1L~fjo?t1@4X_|8Ob$$G6NMsZv%VBAswGin${Y*f3Nr$MZ%W<%WBtf99{9~kKvjMO90B__@nKw7=a!1plksR-A9JIsMA90pUsX6&fr1n?*=$m0&j*8`lm1O>@c!bYMQ8YM`Y;#@E${3l7Pjdw-OK44#MSW^rpQ8k{fbHmc<Nm5<QZ~5fN|Hz^tm*3Eab(apw7Gg|JCCeHTcT(PW-J+N<1ztvJ{dO$IulG#97>n*x9QKety9#BKw$G%Q4gr%9x>*H8pCvCGygdl9G!7Gs~8oB2x)Y0HLCp~}$$+eX=YOi{nw64pf%BU8uc;J>w<{bm7*YVdAr$PC@-Y2~m;8@8)ER1Z^~;6dx9L}g6yYx<D7KH&)JI?X=y5#vkKo`e#r1!Y0NR*<{|V*WCXrT7zS7yIYG_yuy_%X&w_CdeO4{9d!_P>}#APWML)l({UtqPyh33tI8hs`Ye#aM&l~75>{lDq$9pSS7d8Whiur3C-pq%F#3@0$gcY8_RWY3`@7LP5u+bJoQBl-@aC@;8Tv4cQiq}s5dDF$&={H7&^571xg{D-0#k!n5G#(S9KyrMU$e*Y~bY@7_<4z_|3T&=OouDneQ4_^%&Ur0?jbE+BzP8uvTb+<?7JD!NCa=a8Mp3-%a$5X0Pr)k$s^Y!D;cVU39BBwRnm!$9k#=c#P1u4TWvgw?X7-j)Ry2QC<I`yw+%G!l>(nzlWiN9MKi9myB=ykVRU8+rTU)cpPTsG0sL?&@1<I>yigaYm0b63zN^hJcZm~8j$Q^g=878?D=`OKuKzftWM=v9%J--u~}7L0Jrb|F3iBwhpu*C7Uzc5=63;IbJ77v?zCOJy>YxqNh^g(W14CBQ$CjTw`y3{yjm+k-Bh)nd=nZzIVKt+K7j~$4s*%TAI5dsc(BHKF?p}OsGgR_L?vz?@CzO0^u-6}!1F9nYq55DTTeMms`7-vz4A?;%IMF=rLGNrj{A*k8g9mty0)WMDjNAb(wou#xw&Ai)K3KUBhIv3!RemnS4Fz|)U|cQ@y|Tv*gsyo(Lf1EcG(ML8mnNaBYx^}Cd=Z2eGMHR)L_8-`l*A@CNbdP5RYC@0{YH2_LcG{cH;a#W8qGTJePa3p_t+dDi}Ya;L)6Cw!8d>6UWIq3n)?X*+RT>9j}B?*+JwWB~SO8i9QE)W3FPdTsj!1nSvt)5Q<%Ah~^Uki$nl7sj{8Z0UuprtEc$v`!2Q@-LF#*yUesIj-XiBE'
    b'OsRkfQO>EZW7(mLIaU+cXM(G3OOf|Hc5z4wHt}j?)fENIacozzrvv;Gj%R+AD&mUfp`Gr0={XdgG`yWcEtl20?1)-@vb#6#o>tG3`3d(UFDWOqHzb#_El@vm`i-o%dU95mbyRBX+o?KrbF`)W=g6z6AJOAfZ7U@Gs*`s`peq_%zUSG6(lWi)(sxW9E@b*FB%+0E@n#PXOuKC?A~;y?V&ZGGfZI|Y8zJjoO4k9*TqJ%4^#2n$wzXWv#MME%XZ)c+oKdU6X%(>nN;<g!`8|&#<SrE0JXvsW#q1i*IL%!&DOVdDf!10#grX|lk?0;-VkZP(1dZJjjCrR4nQqikv;Ws;vgLGP(s=1IS;%sZ5SzWwE=;BBb4mp{&FEC)R#T#A7^L5c80upfqAqnP8LrH<S87v?o@C+{p%Wk&v_py(4s=0_0w&`B{(%SCiJUzq`c@P;n=H<8t=e<=mdw3Jh#~l0H1y6A)e)BK}N*;r1oCOg_*n3Vp<w*M`H_0A+k!v*WG@~zk)cy92_EamJb>hVD*=7#~Z0y+AUubrW0Rv%09<Iqj+r~(s+CnN-QO)>1bt}1M@OpVv_W-oSUWOAQXQAQ7McIkrni@n~Z%mEzz`jhybsLYwv`MMr~+gcEP#X#iKU~L{l3^lt#&P1So&a+cr=P@QCz>x$=*+PN&SuF4%Uwal!s><J$1ln72|2&#FG{&jT-}w(0_94AGN6o`}pj0=HTCHO>lhu}Zbj<>C$0SY~{o<$+S>AZ-|0)|xI{hw5;vozc0vCm;BAbho0AW6y^@7R15eZR;UT^ZoTO-N_GBK_>5I2mI@@m~E6%XHiK2fV4pz7UokjCCuaIC9#F)RoHCAvvVl`ML&UM`v%ItE}3YL0&ZmMMdYx#tzCCS&59~}nA6T1)fP0?zPA!b)sMjs*Uka!2p%OU>FI)Tm2IsPIc39SM35CG1^pEOfQ<{4l$A|SDA25+-LnkNk_5MptFA6#nt=VeaF$ve8=zI$SeCOsJk+)KGB%lZ=fFB0CF&54o&yr@!wdl%RBSL=89?D3%4xEk_3nkM&IHZENL0%N@J$ydybp+{t|>`h^3=-h#0vVY($!GUI4WTB^y5cE`JCU$TrCe36)=IcxE=2%Vw;ulTj|8Hn;r?Yn$buUKY>)eo0X6ykcu^zBO_^ld%`PH^qi>tegEMX4m-9<nfRKg39og4`@X%KbO%dK3t6~i8ljMetuNkJEgiyKtdH2omf_`ND2%1Y==}O9o9nXOILnz%Zir0N(T@DBb5tJdf3L2AiG2r*@Of1vufLIyv@9<Yv}L&PdGv0#UrxBoL_zC6AUvl#9`f~lPc@}eS>UhoDihH)ou#PEvc(*Q#)c$ZvO5cWx~*Z;$v=z5#wX4fL_oZ-B)AGoebJ(_zkKjY6{&wKAe^<ODV+1Pj=7QMJ4;p|oCj=NyvkAQsoMabP)0!a(k0W9+q=FdkYu&-+Jr4vc_Uuh^u%m!zXcw>6&qEfFeU)^UqK&rXT6QOn#+8`UM-8|EITXYLz@V<F$tB{1s4X@FE}-|ZMLcvcn$62KzMwzPWaQP^tt(*L~qaET|%f!QdSg3<l?Koy#d%^WEDBH%7n^>D7(g^53opp`}?F{#4(X6k(_0)ns5`qg0!@H&&O^%cm|V5T8(V~uTN@wVxRt~pnpn%yyvKW78U2h)4$~l*IAUxWHL@GJmSY|imu<9AfL1)!%)iKoPI++!yfzUviu#;M1bGEq9;`s>MUKf$_#sF!@|jAuK2Q@WpybXizs$lrTG=^8dVMJ#%2^AAqx2%_Kn}^)2O@&f9jNSa(P)kRrMs^Ma?)ku#YUAzDYgpN4MbwcS);x*UEq9Iz8gx&)UUcdB18y2jtvpEV+v8^4mDHG>)zo+#`Dt(8f_##m=z_>DoiH|D-@AX^7*hPWRu3KeZWG=oVK=q?(M~wG~DFyW;!or*>e)7Mv(dP4r)O)R+S)A#@vF%sd;=p2^$ATWGRKEkb|=kU6`%zkak1um)0spFDho`}obH*~OUzI>g#J87Aq;E;i9`uWBS7?S<kh90c^2=8*wQK!_YNQY&7gUsC=2B$(`<XO|LF0HC-'
    b'z>|rbyPpVKOAFsEYNkSGf_fnRt$LJ~Zw0=)5n!vG>g4@4*x2-D;p9|tg$AJ=XE_`q2$^8))y2XVL@(`6L=ZGkkN)}i=0sJp`LBz$nOwQ6ddf+>N;1MdwJbvc}JxkGOmni`QXl;T5bSf0qDfbJOP{uV?A4%D*YJj1hsu^o<ZaUx|IIhTi421KYIBGdsT<rp3R?P6$!s-!lGz>em8fWl8xWphe5O8zZ(1R6}U5Q@`9^}O)K8haEs(LevNhT7qD=bg24kaVLsVIYtbC&j_xe3ypOsQnNZnNgHoBLwQT6Y-m-nhzeU2&9D6rvPQP?h|Zi;2aybEn7jE)u0rjqoox@?geOYMGM_BE5kse!7t6-cJX-F4Ag`jjh(1d2rIDv{j%mwz0xwJ!s<*j9;hiAR{shz~<UzYRDqnA-lpi74Dyhw2`1tG+=7L3q-p@v59jX={xdXMCC&~%TTv=oGzTmPD~xdQeJyb(|>UXqsA&m1sS9}#$azf(f07fGj+>g60p}A-H*=$z2co_T0;Q+gQD(Pr7%eo>**dQry}O~Jh~^_@@*+FIs$d8q*J;7j$)efCfJ9Z3fnI}zk@*`Vmuu=3DgZ4l8xl4I~F=ZYP3IDV<e^N1F^&`IVh1Qw699E-3~;B8_7Dc{2^c*^8!4C{dvf{J`KeHRH16l2l(#nt2U&Z>LUh7s#1S2zHPz^#S75nu2uZHGT5O?sHH>Qz1TFxw7c6l>WR9+<K{{9Fg}@5v2f;((LcWTGNxL;Tx-9O?7akDPM3$E1}D!vva?iq4>ae9Iq-kca*?Q=`e_Td(^24rnv&S7Yk)@Dk6Q^GSwF6{m#+Jk<34B)v}m&jnw*+pnm04PRS>S_1YH*l$z_~rffFTY_67;PMDIi9;r%)Cta^xDFWT)swMNKDmgtgX=@?j3Vu{LAw(XvNS~Uv5T07pw<H#655z&9EpN0EVcfkro<`o06pfQmCm|tC<Fp7@FZe597Y}Y5jSHn|U;P*k2vUdgtMiaFUVL<)nJZU!^xjcsg<yH#{MK=!TR}QEI@XpOzcVJK%&Ei4cTUD8>AtHP67>a#kf;Eu58Z3Dj29xw2{Zzc|4s3ps;@<deBbeuujrtAhmh8FE_oo&DeNfk?`JFtD5Z0!vwU(Uj$qZkWX1gl5qbx-81jcx~%l)v8#k+A$no8`0u;L^EtL%L>!YjcFx-Y0HvTbdbuOwoK?XNJVBKjs2ob_!f_&8KI44d0Rm2YLyiA63ss6jf=`HIcu*AnZnO?tBLB@W)#X;NsXO!$(dDrtMYvqt@?9+!hpWmexua6I#od|hcff&-s8#Xo9|&+B$eaq*9qZ1dp3kXm{q&#e6^jDgqVe=S8#jtP6F)6P@SJLy{p<X?hxF*omnc0iPLTHeZG!BPaFeFd@|wM!lIUKFv%8VXL?+`1aR6T|O_e%$321~KkIq&g0&MtC~!b4yb+WNJC8{n)-DW-AMwyz&c5S-W9(YvdHuZTL);&Zif~APr%uN-jq=NFI=yc^@ui)pncO_O$s6R!5`Y#a73>Dy&Cpt^4mXZ^CSGW}9kmuPu1tg)ySoha!Yh$(JmBft(rZNzx(<BNdrAXxj&c3UW*wh|i%8r}M5Fw#RMhF!Y*=E%TJj$=`l|=A9c2)$q2EX}JoD**M`AYkJG#e#!DQ5C6qv?(&KJ>e3um8JfHXv!PNa_%f<9@Z@P!3WUL;h~`#Rlj)O|!^Ev9e$0`h#0I51rBpmiKDbG8BedprP}$h{ahT%_(Djp9$^O;w-(ZavmZ0deqCEhBbO<es=&*mf(833Orir*xIUVp3)+E@%3O-<~3+7;VzmDz69d9`}Vwbsv0OlPLAn+B@6-lIbMSyyGs&fT1yeJ}PT6lroTFy0QpZ!@3lphY2$MwB%&Prwk5(GM{M(NJbRHV$IL21bSl%?&_?*fA@5glA<5#O*x&%ib|yFMj|p;G<B&r;vJj70w1BIRN*E^;5}lncos;L>4S=+h4Kg4+{Nfkj(>R^)J^aUPL&MCxG$?hGl_d|(%I9|GkJzgmEH9gFr(z?~U+yNqZ9FY4efV7sG96(e}eCmmvE2?f~`%BG=8xek%KxD'
    b'po=&R+z%+B71kW?~}15BHdg^(c`GnA_WwK2ibbkKte+GyZp+%LNgeo*}?JWRrFQexS$(w+r3fPcWpn+}j8KccfB`zbZ0d!aR5V@DbgE0tCrY|E|uh-IhYZ$YtYGaPDvNf@<E)wdjeu$FhRMxhM?Gvopl}zYttWec4&j+S&}_$M7v>gt)V5^k_RKXF)xJyaS){=@^jEYX=BsrQb^TI6DE$`Kb*`A=16~T~KxiS^`!je33l^X7h%{0p!PF01I@p!3NZ@04Ub0eo9hd><v<v2dHlBY2u=aKl>@}#9n8vn&`4%WgM!bGQsoGTJO4+I4}_vH=$U&Vc1I2G7g#wkUK@|Q918tklAnKO#<@KKvd-Bvj~Uep-Myyo+MF>{c7q2^&V$p<CYz`N}l9IJkUAaiHO(JCVb{@v|*xk9Uso)_Q3N6hY%&0Cwo%kq=H?~CQh54HRf20Q`^#L*hATBjMLj=b|j3=B4ciO;IK>(!;6!x=OkLiES*3Pk=Aaza#}%NQMJ5J`^W(Rr5*GgDkD}dSXcW#%+N@k3G9kB>t%3Bnvd{|E#*XDin7nRMUEXjShXc@rX>_U{L|V@)_q@If;Gz%4;HBOJ1WLSp6?!jw&jRhTb8ZBd%}?~Zuz?FWxNag72G}mV-}kHVSV(2;|tnDJT!6x``}a^Gpw<=_}W54m`C5#2*M^Bndj<zbC(2E{tf1haO`Oi`Fp40Ua4ejN=YHRZQ6ot>Gv<|e*+OUIZ`jt_?D617cC8nuH&}2-lI(ktN{YRlnNEp+9NnZq@FX^eS_fpd9j`yc2y&;IHbH=N&-R#8V!zuo(=8*KQF*3Cpbi`gYgiu1Y{CV3=$k;^w=G<UXHxgM>J$QP_jrx3K=-{aGu5C-eitr?4JEgZ!tI&eX3mQGWimKqh)4r)%;2pw<J(7)}6g>$3Ga0{K@Pi+kI*2dtEoT;6;Cr6l$@y^TQY?lC)$n1zQgA9>F*2ufs%a3WHBSot)ahb(5OLiSIr}nx}{Ez-HENR%URs$V+KkRsyun{z7zIByO|%Km_-CaHk6KQ|<Z-{1*q6$o1@VZ54L)0S5+gK<5N5U`Z_yZK5hU8d*-r%$IK=itrk0$^u3GsW$h$H9l6?Qe2ZFLM}XB%$d2AIGdAlajs*PreguKUFg&9*-2YqQS!<vzgB9B&XbHTByT9lAu^C3wO?X`SoTN<Xjc=4T@K@9@t<S*k5-9NF&~*#hDu@-V*&u<p6X^D(_j~{g3^%HIwaGyap|^IcN5jP4=Fmpz?0Be{_V$CDvvNlIC`9nmLVCk<^H(VMuF9k_wx$aYL641o%!%Py#N5_?w|qjW!kZ;r?GYQYo3(zsm{*kby<HBXmcf1L4vd8yzjmt0=0BFhNor*v}4ILuZxe)bd-H6I5WVDpUPiYPv2>6a=wBU>r@#xWI!rPEyncQHIM6fvB97L^QNxJm>j_PXnEJ|5j}l7=#-Ct|7BZ6-Ai+-_h78Zjv*|wPv4Vg1O1b{;t5*<5^URNlnq*i+=;p<Nfle0wNTSx(uE)DB$+;(wsN*Ncm39ebpB(zQUiZ)dPI5<I};K*BTBoOUYiJy6O&0)cNh%KLmnOJQWhQizlhw6H=wtG#{m6bFJt__=VvLOxC3=A$s*l#TWAEFHXg{zT+e>0U%EQFJh-g(a}$X+?sluQ@$-~IfdQ`uC>2}RTQv56Z`=B5+F@AuVO^EUo^G?Na_zG*%~DEft>l%2Ony`HM8az3w!N2UY24-~0yMWXojQDS5Wy3NL|yPl<COJJnJWaWf<bA#mcZE7R|MZCvJ(RG0Mh+6o?oI~Z)F^O{fu#MlC+xb=~b`XErcPCK}#f(_6%7V9pcb;a8+XvV$jonfKlE;wc~>QE@ZOx?91p@h!A;+cX01YW;ZAF_>{H6Z?8MD2WJUr%AvvK?ni(>A#VtMR;c-sLrjYYJlZbZk9*W2#Ysdl%qA(0C)`LQkNBNax||ifV<7r8JzH5XtEyLC76&{y4Tu~-ZUc?YP9tZ7DsHSG`e((JJRi+Sr4cDE<viC1D8xsS5ZL!{X@iE20gLpk1%gJXK8jnzbRTY$PA;O6L1f$6>W6AWxlH@o'
    b'!M1byJ4NI0l(a3Z5hIM$WOwK&-FW^DstBxgXke#Gl8><O9_O})Wv{sm8mL*`X{=#ZM;clr$CoG(WEFRCsTCoOpMi380KtVxt|dsy8js;MkxBkuxeC)>t`#y^T^@t7<QSCyNX!gwst+c9vkg^8C<c@K@!mvqq|^#~oR*8H2<sz>(%NkHS;z>MiA!RU-QS1(@K1_$78#mZ^Ld=22|{nkN{&nK>fP&KCNeaxvv&b%W1Fo>A5!_v*w@Z<6uzpgf3R>p$_nA;a6D%gt4RI&3w=0Q?OQnYI33k9v3_Mj9CDWjH*G^`fHrQZ(Sg?PPNC;l)@El*CMu_8yfhot{^4r~CS0|84D82-UE(&V!Nkw!si5kE)}`~DuIw@-{c}0p47$Vc)^}+X`kx>*`g<O6(_y0L?Vg)M(~zk`zAbrT`bwbBKB_L@$?8i99fkxUM&d-*OI=w7I=`%9bHV{!|L}+8c;SNy9trlBXMg*<w^H>#N&X->zG@b{zM&*N`xkj7=qiZ(wt(<`?lU&0D*Bz9=V`yN`|AmQ-&yN~@#^PmC*;$J9iH#&S!SmNuHmZ{z+6*&js1Yc);C`kw(ug7qs0(u|Ks#JZ|8UFGjT+7mv@%Bua;VbgMQyy?e#&3>GV|L{X?S|QuBUJa~+zOY7S43_gCy&dEhb0qWL`FUJd%ZJe;)^JHb;~ys+Ku&hOcBvrnbFin+CIk3UdIN*sNtWVAhsv@M1$-nJzAJ{s86poCD-_nt!}SH8;5x#<!7S<B0i-YajwgQCZV-s~$f&5o7T#mOIL69+4hR2fS$wXZm1YD}xrARU_qF|;+&zeS`5yvID`+H*5SFQqeFaJ{P9UmKkbTU(XRc`Lwz46Z^UG9<Q-EI!9r#kDz}7nl%g*Bo;5&2-?<1;ITB2a-BP@~)s2!P6N(J0??a2VJ7CI{6(N)nDW|yv96ZtZ>`;B9fm4LD7D?ChFqx3fQeB+Zy;qrujzl(d=rphtn22*VpOl=V~8gK-}9>bLRwFU?cq1yW)Q?t)HDGss{TN>d7v_GOqj8`UOcAcHnj!lDWDsrPkGaLi*+CPT0TejQ|E#8+@ihmEDAXNmiNDH&pPIe&mD^1=-FE#fb-N-)UvD0g!KdZ<-K(FX{9(Q-)L0e54dd0_|}v0QNnU%(LzeN5fq+vdSzsOVn0?qkw2-WGex+BuPI_#ELH3OU&b8oXEy^dx7=EUu(+~`~)+a0_jt=OqOq_S+a)BQ9UpelN$~0#D8!30aIl;^A&r@V&GUWNT_E#Q=7%-;^6FFH71kn5Z2Io3=c-L57EhA%@yd_&_w(9Y>6v>i0oi98tr-n0VZ@Cr+bswXe#ldZDY@_7yL={Gg2dUei2WG(#HTI2o_CL;LPU?#9tbjGaI)PwB&Wy<<lk2pZ5~lozWsniRg1AX1;x;#M!+dbDHX5zOfc$uGS0gbe=Utf}fPIUEF?3rY5q#*bUrdAs{)8TZSk4;YgyG=VTINz#=y8Y3Zt+qOE*+L8gA~5rqzCIBB0B&mI#0j}$=5)VUpS;P8e&b9Z}b_sJre3*yz6C*sX03CCq%#`CYLc;Sx0h9!`*SlD3MlWixnqAJ%?J5fNlC$k)4J@hqNv|BMbpio~|>I_zU@EqeL9Yo|VeUGc2VE-u>4684SjK7c@8}(3}-PFjdO7Uv=W=h<X<_I!s+>VZ1elbWxG47~<VFaACRduIkxEKdd&gppy8ajA)nY@ZtR1OCV3OD%A(|A#fR)JYjI4QCFxOXQn_%3@d)CAYC^I+4{4epw2InLybJt7jHRAmG{phh?WXL)d`%Vgz@^bMENPw3AS@$N`;I(uS%A0ICpcMJ*1>8Y&tTyx0TBPEAi6-fDuTf&%iJBI-^U!sT$*Ob(G(J%&rV^-vcG{u3?pd`7}i9u(oyEdYK#X>--gR>gNtOU;;3_jFcBjrM1{>tkuu}d*Qfoe@#_54zyH=fcer>=-1ELL~zUUCIcQ2tiO1UoD?@z|}~pz9V{lAEK4@CkWC;vTf~z!H@^+lS1(DL6Qd&dh=nm%h}g#<4Oiw0`C}fs8+%x;rDO2Ta+Mm#-K)yfgzfZZn34G;nHo>}VaFqT0'
    b'?r$l$cKPK!He_3PDOz5u4V5TA3!joJzBjo*1(8cU1#eD;ux_AAoM2!VV+&`Bz#nT5!YEw0<zL{`3x8}ex?=$Fl}T(^x?fCVKp-YUjBUZrLILBfhaD$|672%Pk&EEU=h)kZ46r#k(XX0qBpx`+1vPJB$J%MW<Q#W3}!qAcSMIA@|cmT{1V<@>M!>(D>OvYLg@l{kS0ky4}*_s3W%ES%xhr$5CCz3^QOT6{e9?TMI2gze+sgC0%YP^RxAIju*06j8a`YJ(2lyDXG4TW`gk%qFLcp@l${q2zqKykD$s&13%ea*~yz#dc`l1OY)^jF(04STWOQg{hN)&nu6T9?^;6p}1z;q)L+P5&MXB#6#_OK{@cb9FbSkn{-!sz+PB(bB-XESzMj0SfNUT+gK`ajTp^;P_XdW4SR&XjO-znU^33PjHtLZ`mN~)MSF+(z-;lRJ&hm_HQe(;**cec3RXc`Hpd^ZR+coO3NnR;D7U0@|2^zTTp3VRQLNB|{48sw_GSUQnvRjGQzL2Nco!^l(di%u-bkjT*LQ`j+brC}m#W=YKu1tE(u%~k?)?j7NO4LTWZEMl(!9o-y%Go>4hX#2`M9zoq2^c6r*>plZrRHgz>%NMo9TE@5!eHwDYE|`NgG>hsYR_INVMgy&hqLhR3?iHDbSy+?+1m`_BUGIH|~9w@isl&RGsrd-@W-5!%A8z$$9temm?<Z<I6(=m$wI8M;GwJRI3OlU4bA{mb-9NBR2$dKLOK_qo(lFtQ0FPmv9^Ou05*Om*;3OP66Z2Kio&Qzm#&O(YCpZ79^GOG0O6e-4%!`3f}vYdImmlBl--j<dkqgOB{SQ7xi}xzA-C3hw8U>8lk9?Yi_s{14Lb@Zf|0|@Bu3=(|e-XP`ID3f*q>o5)3$>ip*5~xf<vazBM$$zl><57mEaa6ANb#sgOs9;z-L)J5(WFr?K|FPushH9tan5qxPT7wD%veuNADOSz{6qnK)I#Hl<KS9oJC7yf-C6;vj&3MR5Hhh|cdA!dob1l#5~IgADkXQ*uc5UFANmlI<w`>!Gl^tozZO{RkAUE0r|iTcdBYOsI3P31%joOV=Pm14r+>+EKjm6Y0M%a=8nM*<cQ>*wWiPGL@AL$cbB9!I)+Mb74HXni&b#F;fpDtSZttzSomV?{*=Tij<yk^LSDN!8N%RSj&xM{+ukE#=a<C^Ch>M*y%lngSiA%<ElXV6nfM_dw??1Gw54Z%U*%RKDQ0l&)SFZ@ptabHCb9mXiC2J9RKkv9qEPgb}X#>mMr=@dCUin(J!d?PSFK4rE~8B<atw)AY&REDUug8SOJ=I6(dgzI$piUM}AOf)3HH9WB~lEi=xrZmbWK~^VcC<I1&GE!aP34>S)9zVYPA)sH#U0124k*@oNbF?mMbJ9%NA|f;;AN2FlmRxqF4HM=288iBXX<^=2_>US3HEY9KC1>39Tw9|!EEyJ`xCX`}t*MHYjtjOSyU<J)a1011)VPiMIRJ8dD8`HqHV8y`b8)TDxvPRtb7QBt;XI2yF(?AJj_8-V(F&lmJ>s(=Ce+lE3<!_U1}yvkk-Gktn~`C?(aOu8)&bE_3_W{AP-@pS#&KvM~8$BJ)E=I3wz9X{pXM+N4t!a$>8?S`C)<eWefcmr{~BokBudCS3s3!1TO9N_hhg(_4=H51d^S7}U3AZ>hDDKnmgL)XuQ1@+b}9^&v}&g)K_<EGyEdw*pGK~K<^;hA-JVc#%5;eC=ed4q4nK)PJ^ve|YzX$*%iJ!0Zt9)Iw9%P;u5{8nkt!;bK(7#8qt0bb-kTFL>5-AKZ6OzZ`D;34uBneyJUF9(brA9_ISThd?sl0a>1nX`Ga<aV_lF{GwQekOO>lxP%ncJGny&yrNFmrbEU2&kKcaMX_O3fR|L4+lVn+0;=ky^lxs?&p{J>qQqqucN^s?YA*7JGg-;jfLWkJmhTv8*(f1X7CeUU{*}33=$iW&NCQ#Q1(I=^kuZe)ci>4yERLQw)QqWc;gN&EU{+GgKebxpBx4E*dC)}r5;f>jiVa|`!oKf-;R&M81Q+8^wRKn_4uH6GX(lPa)cOtM0}z<N?<C_L'
    b'IxdrrGuB(vs&CDsHO3g{;*&+^%xAc`a|BwC0vkWZ(sE9fr|aYRRqI%QmQ+=KK(}ZinZU5t_uV!i|YL}I&;L)NTKBW#=~htT{6O-|6P!`qDK!`OA)JGl_8-PnIB0L*||LFOuf`J0P4j%`Y8<+GjU4vR*K$X+G`zy7V!@68Ht7-EA(YpNSbbT6O-lgM5E70ZQCq`rTkxPGJ=Lv%)*ET%yPk*=}=m+!r3YH^H*LW@Eg(Lle%42<{&c<+F~GiIcsW(V>U8nTIz#SL0}%SNM|~xKk;7*a6O?Jc=fvTCzmW)SsfuKnA4~`^e@MbkaDIU(W2xV^1KS4z!Ew0%>?p!bq-BNRY+9EehjJ5&Y>g0(qCO*(arLA?U+!e<uz~**TK2^NgI&PnNN@nIuU8Hy(><_`s9e82O;wFb;hyeyTl)D3A<~PHO0F$J;rodE$6Epgw+pcqinrf_Pv+Zy~*X6FqL32Ga(Oup{|MYfjyJKwaqnd(Um!8khg6^A9~2_g?0R`8q?GEsYI1Ss>f^uz(5X4gK8Ayg=~`|&Nb=k=4878ea((jHSKVgvAb@n3#gGy|FsUO>?p$*qM9ry*hcxD3wUt0MFEq+U6YdLc(TkVJ{AsF_aWI1wj?M$Imz!e{-dWvd?4PaE;PeosY6?_!nj(c&!jG$Ol|qsmSNK=wajxBSmWTtJUO5QBMkK+5MMFCn(|Aymkf7?75&a0sPg}<1G#*u=l~C(9BZ&PICmsedk8==wYn=NDL6w6iKcn!B1N*Crb@{2%M1!HOZA7I>xx7sQ?p6E`VY(QYMtEZy@AVME+sMN5sz);Bo~5E@yWNBVm2$5@D>ctH0-uJ)Yj;$0EyYLt3NuN#Ocpvw9uY_n(y90ZmXzYswS6^NT~2jdp!`&v)%BSfN6h0XoQ})q+ID(9b$RYwn}306zD5KN|=Zp?kKSWdBYw_T-vXy%DiTdZ?AB~TeKFrla3w`L2fL_E+P}E`^w|CwS*sz@YXOT_M~}{1rhJ*H-LaOu}}oAi<$&qq#US%p+Q&oA`U%SO^K*4w`oLjoiQ(^%1Wf-?@;>Zn*<?^k2b~51&6{OX-LJ)`&Q(3Zfam2fzbUdykbMCB~<=(sg6bwAg6&{Gebz2^W}ipNi`d1GP-nbX|T$5k)ly#KIsSn6`R-bej9JdGc;AvZt1x0(ya5Uok|?17!S&4j{vwzyViCovTl)(^f-vIRFCN(KfH{SO+8&rQ)O?~Cluc1ko|Nn)Tmcz?0e+xBpPPcri)D_BM4-*Dn+{d;W@-!3H%$76r`VUZ`*KG(^TD;X;{9hYN(FzJK&aC$H5iGhO>aAp|4IX@}B5>U2uv?w-lxA8d%8jyK$z-n+uyluI;9eL{=c%-F~?gWh(<cS166tg8Vl+Wyx*10KA@3VwX%bK-83NWN_hexYS#jnuDS>O-P)<tVgr(ASq4Rov0?Nf4iWXfY-jc_H45773?#LR&G#lQMBW_B=XP2TRTP84m~Y@B!XQ!bmpYiI%-yxIEI~%$H9rH<1x_U&=3G7XiFtmqO=W|dfCx<ol6*nK<vZ^D}ihZY(spmQyA;xW*c448fmO7j^|oK*f&^kIENSSOmoH`^Pc!dWy^8;MCASMCls-DuRG5}fGziIN?g^v{gC(n`PGh9VoESv$J~6EJE980xnt();6rNvFa?8%ln|bCRn&(P5~nLcA6KPb7#zuvlhmi>bpiXUmdJ4hs_O-M?sJu=M~iNN3w@comS9#jmow{TGh@Kh{Ar-FL6nBGj&DsR%p8*NpNy%LqRF+N7K0JG?JK}2z8(y6*kaD7FW*iwy6A&{%=&_zgZ`mJ0#p?5Wr(k6L@4VQdu%+%xfCEmiC7R+8w;l_h23v`Diaa~jXI)x!p-u#IJ8~<=nrdGQpZ^0VVx}*XVYb7&{-l9Dcc<87&qv@5zmiz#~&!U($E0Gp6j*|#pKOyT?!K_{Ce|{?FCY*CP(9b&lVeLRcnaR|7TX}6wT?gJ-CzLKEIB^Kxefg<k5uD*?A(5DRyi9Y9VH4s&R#cgV6-ylJ{w=PT4SD>crTgCFT*G!p3GbpA`aE&R=?D_;<~etg;(44@BT2|DwG'
    b'XfWilRW$9F!Uk@NY%LogMRIS<TvJ*H=6J!UGEIRz_q~@mOZpk2Sa9m0M`^II37h|cBr;~q}8HoCqZn`%yBat|dK3lxqsn!^{?thCycrgFgK0ITWR4L4A;L9%~GhWdP8~w^sU>2m)F}Vkat^_aO4K#VdaTSj9a_&WoHZtYSuysbQ^#^ZCEt63V9pJZNc?g1Ao;O>t@2SU!d7u>k>zJcp|M@us@#Z%$nOB8pnHG_;?JUroa~Q`X1#6s5;DNtRzlkjXi1=#2<t`EwDuE4M<`~X2GHJUav>6r9uidG;DsB%LJ~(`4`pflpib(~m($g!*L5$|j;zDyoEvO(fxJa&C1W*#s2dqqQmXjY$E@I_y?2)BwFo*;lQcL4r7Zn|t2r_u+F<y?3TL|xR=V91eGsMZt_qZ1*R43x;&y1cCY&?6%XAGOrxr!p7c*B*mV2`<(33Bx8Wzmj6%s=MJRQ|@>VEH-Qo;U>NG1uTdPL+Y8Z5Up%T}0$oWik|v#|p83;gcRSWxub2Vm9-zE4@jjn%?ZVK{Oka6>~}j(fxDQCWDUb)jXEi{E)M%@E)WbP<$nm+p1F(9Fs!%$252YCHaOz<=0iQXK>t5^nk~6aj<;R289)5kJ2%j5^f2eJWy9WJG8gk7Z|Z95jfaBSFhUU?H$#p-<zS}C$TlbHR;1N6Q~whbAJv3P_cy?^rT_AZ;w<x>WpV6kYpjVq`DhVCzo=S1iLJH7b{AOGngLU_zM{JZVa>isUcE^LjdU+kK?Cwm%bE(BPGQC^8P-a(Krv8kFulM*ezfOh-HF~uZHe@hbz$MAX3YgxlLae^kVw8a440uKJp54=pRBi=kvjTg^ah13#}~M2OfCbse#kE6ftx2`{oEV(i~{te^k{l7NHU*$6UeG0-(hzG!Qry4ISuym{5&*6=uT_h}Gq$bDy6mqV2YTpgDRsN_5pU6&N&y5F)Z6=MAu0?#r}Jrk+7TiNqVSA(M~nK8j2=-cajg5q<E<dUJMVp8*eK-FTvssY<)cY=?2*{=|jAq_!Hr{}?UA<!1+LINS_rDCF2j60T}mA%0J*NV_p5Fz;|Kte@mb!Y2LRdTg1{b<>^?jD!S*0(n~SRv*qHw6p^+Uw`KfFAGkn|2$4BR0>2ipgIypVLMZX+FlRE{E5dRg?^=+t28$-KT6CnR+s|iTKHqzYqM69iem;=uXs+9CU!=)+0;l9+DcuGw@)o<Crd~u=*6W}Zb%lSMhBH!&V0V*3rWT9io7SG?BIqgK_<c>D)1c?=|ggbEVW(y+;vbaK9H?q0b@we%F{~+ENuoi*+k_-=(d2UOG!acu43VhId{=8hrOF2Mzaf4=q3&@<jQr8UjVMAOBg<zk~i*XpT#M;3{{b(nH*KsO=0jVc7-z&%j%mO-xYU=_>Mtc@f*^rDzLUuKygglnT!qbn+vAHVZ3N87RJ9)1wDpcdJ3}>t~$;@hKFPWg45uBH^P-Uigtv$3j1Bjbp3X2`LCmCl{)!@stxI(ni4sbMS|20m(R^i(lk~=cKO#ItcZ!mJG)L(w<VP_Xvs*qc%2-_M+fvN0z|;&{X(5bjqg&;xt5OB41r_SLYlssK{!D8CW{O+Z#P&jKRJ=$%0rByC@VcW#-njHA&+K`*Y11PnToSuK0yUY)ggAQi!3%MT_Ps~=CS~7JyxqWcCuac=E6<evK#MWm|OV>@GqlKTGK`nV|UjljDJP!Zf2DUb43pzYnh0N*y%>nnPdnf0hm|xn2OrBG=vB-V7B?XB3L{pTx!Z77nylrasZpcj@BXVg`6AxyqJ-V5VQUPMB9t4(|LPl@VPlp+XHNxlbEPAY6w$qmxhY#!?hg>#B|FFF1A_*@xvgSzzOo`th;H`$1ZU*s6)eRsW1vdOl#I@VEsiLUJW>FM|~w=H2@@ch!bJX;jx<-AcZLF;LA<%PXn0JKq`dr`3M6$-KJTQb|Z9>F-?~zUL7iJHx4^zSHxXt*1iQ|=nH?5{(zq^BB4X))5md0nOm8Is2eQ#9yPhU43ClYN=_=@M3j4Qb+X#po~M$`EL#JFv^lPy>5c7N6E)q;Z)dol7Wv_=C0EP@=<itA>tOf+2D'
    b'cWd8Ym%^DQGK?TL%q525hlXiwn$7zZp^LnGgdTf914+G$*!7k_FI2N?V64>({uw*c1QYyc|^sA>r+KJ&KiMYo<!Z-!q2KMJV2RRpxh5Uv@zL*_PB4bcWUXkq3;z#+_iw!B#m?buY#OP$W+a!C}}Vt;1CTS0F-o+$&@bdhsU-u{PzB{5x;PS#x-$*27B{TK0-pg|K|doiR%?BW>EjFCg4s=Hq2>MiJ`sE3pR3$njt=`O%d@AEr!?)&M!ZIzyF0hg1K`$?s<SfT@PygSphk$&GyWJ!b>?Fany$3{Zrda7`OrW2hs3TkLvnC+G=lwYbW#HP%})duCVnyM>CqMnZo;NGTHe#`C@TU4oO#L!R4mjxNi>*y$v5_zx21_N)|TDGwEgHOc?L=_s^9<jERS8?@IHHNhO1%<^xwA9^BE<%iES?o9z59PZ6-7i!K>q&hmeFIJ3U=sES1PHnCSu(Dn3#}(XLb&?T?6uzC3)jermfeUB<?C{gsbd|E3op0bN#51EL<Yc8nC!oZS^Il7dWL2;vaHSA=$!GwMG0joOjIFu1R%Q~0<z5{E+nUZSGw15m`oQ)(Ifm0{DJLr^(rMHvjmbQeZ#`|Q7X_^Q02kM~Fk-0L4)X9N61O`Y$FgExOqca0!DO_}CK=vsvXb4Wl@8A)d3cT+=SoLg{(}n_C=~U_0-zHk>aARGC^57Sp^mxaW51NSHVWWasK!%2a!?OYz%NH1$xSi&`LncvK15N*!K*`(T`~098C4ztJe_v8@qtj4aU}K4NR;)?X_rWG)(@dbCm@uHkK=t}P=)1i`%3nvDMkK(&C(@1_`dS_mYe^+xvce})dJZ;wW4fd%<w*>^S3O0L|RV3?ky}w*+XSJ9g|L9A?4(Mx=p6c@Yf)zc5qJ~n<0xtz8Mf0n`a$|yYrQ^CVb5#-be$D4ey`E1%jSjl_9x~m*E;^=(QQEpouKN&ua3=^F=&6vqT|-JVN+rD<%N`M=cwo+^IabUrt?b6cC`LnpnPofQ1xX#y72^97IqHfKeov3pb=Neb}=s7d;MN@XgWZCu>&A0$ujrSj2XyObw;RiYm=R%poZx*odD9OZWF%-EQ?`YbhR|`Oo*m0sk$XnRKnShZ4m?TMK>iuCb^{uLdq5LhgzVu2^BkGI%}nLFV2#k3`__&&2K~h^!q029VL!Sc9s-Z!H250j@=-z;_#Fp2d$5+6#g=f1wad5h<4=I3F)zv;=T8+$}H1k$;eh*2VCXY*ZF~7&O`ld{HlTYXIF?FrbBQ6a^iqV2~SlDisW#ZJI<gU$sogZGp>DR=l~r*uX-e9G@|yVU>#&czY#SOyLxkr3_Oam;y}KP3|AeWX5x|v{7%MAMMkW`0fo+KhVddm&*A3GdTm#XLF3-K>hBif5&HcRD>@If$!qX#MV-M&iU<y4C?y%Vn0bV1bZTi>3`pHYkf_1#WDT`xFC>clgiYGVWC+OXt9jciKIc#TLm*X$mXvbvI2ri;K=+?c?xbbiZ+pYGhUPiKIuPy1Q`c}mom!x2WaDDJ`ullLAm=DaTk&AW3v6DxMGPRQ%`jc0Zz^>u7sOvDbbSfXq^xkDQ<sK57Y-#N8%si2Ki+M3aH;9g4qVayj9u|<|w@=+w9&}n<kFI3SHqIXQ;0+OC_sb1xydWH;!x%vWJ;y{2b@Rr#<|R3VKf<7{}KD&NT`})$Ka9QRXh`Q&`*tUP!?1z_P7n0*}yJ7tXh=WntCpN-KmtdubVB1fztV+dMvDN_xfnRcTwuou;MhjJ_CfK(g5%;+VlpBl0#SVyx`lJwW1qyH^O4FQ3l>LX~O>;9sh8VVdt#1m#{@W7eW;fYosFpa!G!9BCAEyHwk`L3%|Xys&4FB~=q!1ic7QVLUkPa(~rOW?nV5@Bonh@6`_V85^WgV~zODDa{QsJz8pA8m1YYvz?5`u6YV430BidY_BtsNg8M%SWJ?P7!{cuZ{h8GsQ<p^D@Q7jQ;$PHh8~FIsmT(}uy@m3<4uRjFzcj(Q4-QNe{Lo?m~Xd3bW?h)IW)-6^KsqC-ytC5`_w_;mbOPzOyexPDGERn*@d_1Qj^P_p2*_|g7{}MCym#F'
    b'Nf>0?5AuKuI^l0%yv`xl79x42G8n;$qkjS8LNZK>ZdU>YGI-Zp0>_wKUZ395afm`Undtx@x!b#e2Km)QTy@Enm!w!Z&f7_r(wIw6rAH9_xb<~{3MsDR(r>*xhYxJjiowxIf)E62{$HcFUkZqH)Yh2|HVWZT>jsYWTSkuWa*sf+wyOR9^U0-WQjrUq9T@t4EpZJ_b5k#`aE=+hYM29ZyTzo8TKZH<A${v#O6fgx6Kz|><MHbVh<Pb)#9vlbO5AB4e(P!_!v)$`5TV(;(=*kSW7zt072Vj%$Rt-_SAJ^-SLvPK3jb_S9Q1R_X&mRHC+T4NX0)nHwMVd4`j{J~H8VUsP{ro<iT>qxIP{Crl}kk7Iav4s(D`Oc&56*TTDczimqx~#h~*iTpZAhR->*YPIVYr{?sQoKQF1kXX{kEm@ki1Rh(FHRt5n!DXUl!KtoZLOK=RCy`NON3L*m^iLyJlT4F0S&BOXZnkaGkWY;|)apPpT0{8GGt^P&or)UuM^XnGZJS}85FxHmVHI2tT?!ldRtwcM2200hLH8`gzo776;RUJ`JtB=b*afz*vXhxMHfc*-`XJ>a*+?%@YQm2N<`0{AD-&JMi&hJ`Q6F+8JHvSle6S>FGZ=3#|4R=(D=o>msovPTJ@ROzbVVBAl8#qH*X(svUI9}Acg8s)wxDu^Y}E0CTk2tl*c+z9fMHqz9k8god2PPf^F{bThhBJZ-1Uek+8MSyWlYeN}2`>SLnkxVgheN<!wY}r+%G}Zt4x9O;LB1*pRO%|ewVr4U5(|WlBF#W&W1HnQ-{USoK1wWa?tXeze(>}<_4PT-xmR#^m8?(Cy#@9ImXV2G0;l9hRZ`R>+&>ojfN)58@f9=ys2)neJ+~m{P0~94|_L9@{mDn0dUq$AM^+4mt0mDF!rcA0#=eq;p@#n(exdMYT$6IYnb%_HwbT!t8Eb`fok+ImR!%@3;6gCX&emP94So|fU9^uin&mn7%mE1m-2(~X7V4h@~_IQA=cCUh17_|E^4y1sY+Cg>!124-WyLZ)g6M*Jy_3wJ&g?~Q2K&}(*73v>P<PL5Os1h{O@0t*X-=XCc0G5HdIf~2=X*ld41i&4;a_*Kv`SNemUC><~Mg8duBGrchc3fu5;R-!wT(|Zig5-)A{F#S8)uD<p#|dZDre*+X(A5IhCNYLVOu12%$0`VVoMz}X$uV~Om*5V`T!&)zfGs&FtTGW$YI~v&e%DAfvtX^mtkj#5GukYhbwQsYe)6u`x$Ql1%eq3YQD~_rW0mBIkE!KN4Ms^Uema#cawu$)tl_u~7j?Jm!kIU0`hz%cmEWO(?~DFJ$$z7&bFoz1nVq6Xl3w0axvSua2ZxP0guf`q@|%4tf$#VQtjKA5V2LY^**CK-*k2l;%in(WgOy8h)N3R+dOveT(QaZ$9#zp}j5gSx6~EQ(h8@;@cfYb^j`uj{tMo;Lt80`n2tAP3By9KcBYkgI3Nbr7mh{!W22CVB^a?e~*z&*=6GLX>0Qk{<t6lizZ>cXQ?`?nmAefcDVX>>4iRc!OE}&3ExPwo{ULKZKwo?N#fW|F|FwfpIg8@0!T{6KD%K5OqU}d47G70StsRyQWv1|Ga_Q&lKS`rjc{Fw92%6DozsQXPSO5P4_oXZ{;y-^Hb*cJO3xOoQ^%hyn;y>K5Xlz^)tknkG{g~*6IYNMHw&#5Brf4IlN{+1Rz)X-i5J;0!^QhIX!z>a&8A{$YZtNb=YCa#{)O9S$CXU$9MF^0>qa3=GTmlD{6`~|h52js<!T+fxjBnOv0sejt)JAgij$H}nU3c>;N7`AUCov<hAt}JY8AdxqmX*DiI`_#_J>Zumm_z>*ZG-Sfk#H8iroxv%lnq92;ZPTR&0S0-Rz5mq3&qm)>63J{QGN%2XgX4|KTewz^5jr{@XuPX^t3W(n4u$;xDR6&s=}6Nq5KBC!Z(pSW?Y)LtCaHQ)7k+dur2k54*%H42S!oPGLOk^<(bg!(_~NnH43}SK&Bqin4>6&KadMs<|Cz>VM9I?d?PuIcNz}>3LgW8P=O@gw@c4go^J&beO7EG!6tno%&cIylokNE!Jd~'
    b'QT7)q5g+tQ!tnJ(iG=8G4dDkz59B|K6r*>Kde11Wa>;c`ujv&HqWtfv@pZ{WTJ;gWsLdt2fY3DA*?OJO2NUbH*%mZEy?2)X-v8_?)>)h7dAtkV^?kuIWj|5n&D?%E9iF(ubE!OU&b$gY!nLH?K-vUu<~E_CVEW(45a9kZ~etj@o_U@)|mI?!f~9`9!r)C}xqcr_c<#-Ti52Vs1jhTRD?>(#;j8`3a!-cA=Q8lpKNk}s2R>xR$u#{0-%Yw_Yj|Lez0q+ctS6&$4*K7nxeX=RGtMWagz2FC)P7ubtHMB6!&n{D2}(AcIl;V3T@uGsbvQeYDYsvx~t+K*NuS&HI~sOoYky_zM*G`;p)-uEJwLRCG9#ZEmC*8b59ufH3m+s^{_NM9nM(-}>9k{#>E3~u6?|9jDk`ZZ?C^ZGzF)y&AUwGjf@?W2aJqs&J~?UqCOJY<J@J#pcq%^SHt_GTri^F+ioZ}G(csr2eQwM(C!tO+c{?zn15q>E_%JGFpE<mxIsRs~3NuXsAZJQ}%bz=Q8KXmHIV{i&wpFDLxXc({{%9)7pOqcsDnh-x%Fp_5l>#G-}c;&&^$sz6F7=Bv)+um@w=c9-YRc~dG(81k!aK(k)O3@3s)TjZKciwQPp+iMW95?-0TO_|KvJ{)8!`qtrqB0SmEs_I=nL*C(tOA+VcofX5wKkgD7{%QG%h0uv_UD`*_RdS!?K?4wSaWL~iAZgSKfuX&NjdMlXhNkJ9bkOa=gZ#(yquR><(c}JD?5P<ke*@WkorFY#eG^!IRRi$<Lv1Rhsp|F?5A5##wl~RDnH^2VZg|E89r9~2WU%2pY;4>5Zm8W9g|T9GL>J<p1n5(9!<ln76kELimb?FM3KdbWa-<I;c&;XFiFugJeR5Rx`w^O1VRDv$cKb8ndPu}hQ#TA}%Hnb3;);qUuNsSsovYcgL4br_M{^-8G~@0}lzSxHKz(yB>o_Sm0l@g`Le>bhF%{2Ob|uH7s2Q6A{cFL^yW;Vq#$rkXJZ!R+-#O}He6>4wRqel%@CJ4X%4G&jaSh^@!zbs}E2uFjl~%Oqu0s}}^3L$0QVTVqmn6M+em^TYKd!%O??3~1nAN7iykp@1>>D3J*4)HHLbQUYE$mG}^AXJZU;s<9>&ATowKC9^y))Ki5c%==aJb174q05ir#`yFycRDeVi-04$s_tEOLD3%GYY#e3w52_myXYw@sUTCEnET4&fz_sa3Y@jC!8QjYy0vTlfG7Ue_*QrS2t}>@kW>%uT&LP7ZDs?n(wVq2KxQ@2p(9ojIll!XoNY<KO&*V0H@$}Q&mV=e_&kB+qmOi)|KQGpm`&;z}k(#X$j{6<cFEQ2_9FdwEVo;-aTC)=2XN1s7G98doB}W%21knxr|dhYUpnv#o^Ks(|EXhwabyw@nzX31|${!2SHP?6wy0V>OblHPzbhB^p&_-&tns;1aV?O8Gcuu31Y*;J8>+m?f&qn<q}~5?Y3KEVn7!!8ePpf73Bf7={1|=AbKy&#v2~ov0x$ECla9SA>*LEIe@Z1-3hKfEdHi14bsiq&FCD8n+vkC)O+gaUP6Ekil#VhWtT}?gMm!+;30M%4?JIqIjp5P$dw-WLCquZ1+cIMxVB68`+-SZvU<igFHD8U!+k47eFpQ+F$N%s*qE6rtjKx45oPCoA1*aFjOIJ^9+j4Tnm8T7ZMB-4gm=<^h_95~pfnrnq`nPu;ETn>4g1)q&jq$9>MmhwH2M+(_9f>54)Ou~1(*pF)%H9N$W^xlvSK+|qJ%>?W(x$0_~*MIyfG>m9&N<avfno?PCCnvuRsU~ZxNQsLHz(v25+TWALlRaMzIPX(aH_Yad-8+)jKS`*GtrPJ<q)A4>TRi^Mt`ZINt&=hAFf@&2SXznH<<OGgT3(`&(Vi9RPQih1NS>XO;rHaUXq?4#k<aA*uDu4eB9#?F`wbJAp9stZ6~Fx0#HSy>$~69h^ajT8<X}8x%|TXTj`e;YCY3^dbixqG#}-s~+|3?PiD}vc=m=*~Wujem)3q1ddLFsRelZGB<~p99Q%A4P0j#TJ*NfhP1utoXL<%0da%TJm%tYGWdY)0'
    b'DM(h)&;{Jm7>FU#|QrVI`O?gc6VxD0-FQGy5nJrP8GqK-FfC3<smE85&F#)&i@EzR(Ym}oT*Ba#m9HvGd!m-^!NT+>0KWu?jj-=q`ie3mYd1@T?OLYfY>J<SS)WVtp~|BwH@uXqpVnT*HP|WDW9cbcQj~6-$Q_FhUG1&ohSpKN_ye5p!^>!+6Fal`bd3=rZyH#vxLd`fQ>hlKO3ojBs>AA{J$X38yK0NfTScMOh{JWi`h<37p4uPXGP1>EfEJBp*DIbz9*l#hHwHRy4~qsOrj)y4$)T5UD;}+ytgEfXiMbr6bZ=2&^sCSP^pHRF>SOygeqND6J}RF&=l{^=BR!YH9zrhA*;Z-gEQl30(@susS}B6nQ}bG)}hxb-1avQ83`S)fU>Z9txjorddUg)3k^jrM;bGOOziC-09Wz(Zrc?gaDVd9Tp4u=bj)$d6y)T5y%%c{9^V8`w_1CUeVNRDVnp;XPvtuN1b&83b9u;OwF~>>IJh=q68ghgi3x%_dA4A`+<`0yT=-EeOF4O~^Pr9W3vEW=Y5|I##Vraf5`MNVA}Y*lWd&;lqQlq`qXC(0ew;KBmlxmj?6=gIZ=Tzj;%!c3kqNef_IFnZn|^^uE7&&%fZv?l2fa^bR%Bx@&}Hac?bnsx3#ZlnD=tgK7)KgKDRZ~7Jflj`q))y$4$}7JJ^?-a6}$vcUC<87LC;d|*@9+)d8V+6^_Ii)U@23kpT#AOW=)6;XX(&MrRl_-sv1N)kzSkkk|o>l9e>ZlT#OeoUfLY=iIbI+w{!DoRA*iGN@h2`PXeM|&yxO8Tn!`@h?}!0cd>a|$qsrka7g1TmX~%rgnuV@LTr6`t<f&Vl{qAgJ`?7a*E-deRv(#?tiW^NQ}_7&UE5mHtA#G~D<3gSvsw*Q&lsE%!rZwoF~dz)(AircFmKgn2){(BkT*aAq=&bAya>Fw!WIeQ9ZhrCT*~kRY@e0%?hwtJgzU5&8m6p>ZF(?sKyZ5y+{{dm1N-ct_q{<<@LnD{l)U(LwijMQ+T6@s_tUP<f#3H!ML(%aDjbI|+V5ahPge%12=v)-QAl>*O{+227QF=oA5ltu8hjKcg1Yg@4Yu#{9}S$sDA>Hb4=Oc5#%^^K$atNuqsV<+;vIbJI~2jRRCaIOp`Gl2AQa8PFnp6|1d>D}3|X&NrQWceY%*2?q*EEL#gGH~zJFh>BCCg=u)y#zth%76&2CoM;5K63#|7U)hiG0AnSnlT#FE_|H!kmtB_`G~7g~3$HB8m-L{p#!@^Aq<a;jF?+UD_G=%MQib#F1QG3fAJ7m~u7NTbn~6h7OmZ2^VLG^WQHH>eQ?N88<HXkGg;9^q;q_Y7Yr0@r&;tO=+OOW<t1@qS{kP@umhz!e=dU-k|DSM*x5koLp7SfLAdrTB`X2inBA{@j*JEtC6+YR@$v-kyNSw#Z+p$i5XjI&5edaelE$BEUR7JoXJBX`_EBZ@S~hD%@(8eD?^aeYzgy^vV~Ht3dyrhfJVr4b;E;ln;2#FC;T-VQMNUEZ{out?Z`!jfn|2DroGoa-LK#qP0)HZ(42{>X;rJ!&y4wGf8v4<LjG84NCFRfOq>&S1GLc`U4SoP)X1oTRVN35VtsiP~}b{I%qBWNg?yyqmgUZ%jgqc@@!7GcN@ya1E=`kCbbnf2CE<71k*qPJvPQ`V&Bc&90Negg>4KsHtxR>ueyA|X<RU80P9wOpvS8PkexjbXtNtX(;jx5i~HkyMKK*Gk9PnX3`JVN>UJbB7};sFc>Z5Fh=vpSz}xuI$xl%$<n)I(NP{>2|EQ@A(SuybDCn1e3v;a~Is8+l7V;W~i7M_F_bVL?r0^h>4XLHILp0<d#68IY!j+J^kve9+$pZomQcAezUG&Z63VzN@_vu@)PI|D<Egpp_Wdf9ZbGbFME8F}d>7c>CCJrvKvjjF^F&l?2wHl8SjTgAYuVNV<DyNkdyEk}AMbqLF3W5jIJE~p4<k`2R2h2aw@Nh3hf<-m^*WmT(4%qg_j8T)X)AIpEjZL6rP_kSUR@qxb#bW?jt#X1TCz#Fo@Cmhhc<3km^gEZ47aS!)iV^@h{mJPHpHS;'
    b'$SBDru4GO~IR1YJsz{04W^Re9PIhDpyXP44_FsQSE(NElg+bNOSArzK5)X}^u1Kj7p<UwE4W;Y<@SVA;*&|(KqHZ}o5UETqhvsa28R#38$)<3+30*^b}fel7H?ZXB5O*pp)rtL&OjbyhZ?(<$~1-K4YXku>YrPy3c4GysnWyG4jZNbFq&i*nMl)OW@`!#+bhYFidB=OpRNz$a|9XE+Y8y1QxGJ8?}22`xw%)f`%%cjc}Bc`)jRIe!Ki}hM`yPX=;rM=)5mY9*7OVP6WnB8gB>!q*(tj7o6Q5Jc+pKO~|`I6Fc7E#&XZ*MP#k5cv2d4(9T<5zK7cf43j2podBQYGlxGc_6a=~m!6O7jLTlZTE)LfHN9LY9C0(s>(2o$si0(bc%}me8KBB1sSl9%;l=U6VaK=OG{z6?PteZY!C6f-x!V-+9r-f?z>$Fw{;l+=%CZa01g3S`mM-yFU^wELW}&U3D}uPY#mqdu%MD8J<2<7|o>PRblx1E@q8~1p0ll_1$+NQrWOX-RQVIQ@_%h2xbVZ1M#Bf97$k2eNpMwgDd5n9>9JtqPlQV&%8B`SvyW`TMR0m$M66SU<?0S7-dlw&l|=br~E-;>|*tsPxV9k2uiQhLycwv-p1xoUIGB^%uH%$fhS)aI&&+Iqnw`A&N&vu4*C)hHT!z54P}_?-|^Djen6keQ!FEL(MtFahVFrx_DKbz0n<iYK>eo<cx&BWRT;hGF~MnsN-VS<_993YsDa++QcpdC_Wm1&@|$xPRW<PPjii|l4m(zn?lu1z@o{oGh`LAiQUM(+9TL$ufsP9J=oD2RS3gz)jAKyZs4Su!Tm&a;G@o(QnJ!rOxNJn#%=}}piHP1>B)kIk2Qw<~Pf8QT0i%F3^wOQGKlFLtE^dTcxN|Pz2_Y;|7#N?nHf2k;LA&VA9Za#CGHElRORx+fB+5Rhz9vIC2k%WcB(zEi2eos?k*#MB7OK~06`kH5WR9<E93?&(7}=n!lM7ev0EW-}WgM~hJf)AU7LMKs+oe`gBqwfa1lTCd3GXKv2@^0rVH~r5@N{^uR&4$g|NPgSnn2q68e3^J(YwiBMkt%m`h^B#)XO$0W$){#dXzAid<`$*GO^KkYBK};m{srQdn+WYZb*iu&h{$xkxMg?S}@s9;E=M(xmXEEPZBkwM{Du?>fqeXJd{V5afo+JDi?{y`brgkM6?rNf6><Fm03$`Dclvl^i;Y=eW#U+U;$#x?rxqsJM}ozGx)ND<yuyntk9|E_w?7L<}O(rEZ_;Wjmw3cvip}*5GLt<W$fF|EH#i?hUdU6v;Ejfv5;0VLE>$OJ<pR@5uYH7ekKO?t--%qp0F|JJ8Q{khU~u49DHQF!48rL+nQAO)tEPex^M_>0!RTRvIQg)Vi!xFcG(w<9B&|iyEZeRSrDJ(GI8|x!l-`!?y`3S%?o8dXI9gSIi&h`l9|gh`o#u-Q33~mx+VkBBEsBB+%uMJPhk6G=Vd0=ba7ZERd*paADw9P#cAKf4J1J3N<NSS9i)5UOy{tUw)EBwnk~wx$VY^<?n`G|n2pLN$wY$OZ|A94?lDoxX`2T6OZrH)u~6jUM%CElT?15Z`;8;RA*f9Kw%vGNK#*LyFX8SKzl4)*YJ7Nhu8w+6s9wfZ@6GeDV75BK2dVd3Q-p9Alm&E;pV}?2yBs+`64&`+pMu=f-AkotTA>&$9DX4M<3)w?2CE1Gu9??M5kML1K>OvFu%m#3CrL>H?M9zvuxhWqazvN4=1dOMExkQXGGP1D+;-B-Cv2e%eKI9}<6VJs3RsG4E*>}HU%c}ynW)|yb2-Zd(ic;I^Q``){b3s%?&(l0PVEW@%(JrDA5SKb$qt#PlzOg+{16ChaMR8$eYNa0p~eRZQuB<cqb*sy!A1R%jA<`;b+D!_<ckJZ%h?%39*~+}?Vj1iN0AE$LSUU708RDVn8HEYj@|N$!{a`6n9^C^m^uPmCWa!E4+Nr(nw6kc%UF~IL_x_x74>0c&wgAsN=-KUF2-1-Z)U5fJKpNzJz!Ax)wx4n+n?3r-CMQzCz_K^Zu)m{QlHchh$?LuxCUv34!T9)hV(8Coy'
    b'6vo1sDZJGjah1qQLtFin<9=6Wz%D1xH8s?|H>OuSD?#WmNIdH`qHQzmD@#2Q`_Tb6q|>$v)_#Ku~w}FCNlu3|+3E;$?IP1BmjC63FRF@Hz4{kF8nrcGvGcth8$t$3z=(7*sag^GUMpM-WY!2hDa1<^mHPQF>Nm>@K2{##?Y6RO>xr>K3S5;oaqEq@lYjRHIP#!jxp7_hV{_a;nCn$8w8zKj%1r7QpRH#OiG$aBT_Gnj@Z?i+~*6O5JhxNV_ap*TetkEU#SIsq}V7z3s^MczxWvc)^1m_Qjt<PH-Qp1gnJgs6s+RpUDybiK~XfYgW3(1-ILjb3r;Y4E{wCGz_`uQwMh&r(H9Eksp=@xiQ^HaSa-fld&jqzwHO_$k=}Tj#^^|4+E;_{oM9|Co-pfG)*a0dMSyH{%Q3dag6VGbTqv8v&r4_oV8~JN%ML;RX!KDCCV|gRRRDthh_2r1EtWkJHK!?=!TA3G)i&?yewQjJ=*MuIgOb-soT%(tO9gEqGg$7T4Ba6!XWCTe2Ksf=!D==v+i$stZj64aL9S$aF{m0Al^`?$id;ge);plBD15mQ<Xq?;P+=D2?3pXO45q0ZWnEtV<QO5N8kLqAkEV1k9k&0r>YVPoTM0M>7!C$FU^Q|hY-f)j?F2v{`4S6l?HBc=Yf9nGt!hTlb8$>C=xnIlzVlNQ0NFXr@gD7?yXJNS!U#8+uTz^BJ=Wb<WyFK)McWd%_>;s4z=N3g=b%Ds}Or1Uw<PIB=HnQi{<A<q8b&W(9JFqB>zJC1oJr2t`T!9<p4kKDX=IP!LomTP$A)0|JwwM!c{AT;Dt!SUq6d5WWnD~ZNphLuxO^F0*6}08Py!f58FAfg|Cu-fT-T(Rwy2;zOj?mv$w#f8p$@=sc~OxF0jvL+TS(5K){vrm+b>(VbzOt@yza5I`GVLi9KlzPmexn@mALLptR{;(kD+q-hOLwqPy@d1l4;%n>#LtZ?qqZ)_&0C&(gKt@F!_~J@e*bfsYa204#gry;^_xU}Rq#r*bO@0+79X^GUZ`&s1{A(_fRQX2BkCc?UOuSe7H4s;<lLr&)C}Rx-Cx|2jIhxpo<C*%ybuapio%qw@9~{jIuX!1wH8KmtuVo=t)q7h=KNlx7SQVB9;kR6tb3xy8jGW@dCwuz{Eh<#-b`iGNpVwPZ2@Z8#6KbNT~<>YSqm;z8#TObn}<XO~~;!c69Rkk`z{b{b_k2Y)#%{qohJuI)E&Vj%ESFP%Sk4uNGV{nEIA0%mbm;58N*#^x$U?o9o&w`yJN6&_NHu$Rj*X%0?zxT(R2kg<uBxaQw7sXeNOomUdiA4dzdH2lNj!?9r&EcCRa@Jfgtus>*^lk@>2I)u1KSY-#1O4r-z*&Q04owj%Wf4{1|6A7nsrXnnB-e(#Q#C2LQPZQg~kF(v=FscBcyjt^O<%@3U-HxHm={7j+*GDI5CnQV)ta$AHcTKffUh-~IZo%cB$7!wCFBhZ$Zh8o%MZaKA?Rt|oxbf(q(aBsR+zY@y6`g&f*Hf~q48O!2$`X)g9#Fo}Q+pR%s++9cG%`4cti$U=tBkk{>Sx%H6jOGUh4@3whc7gQwsLnAPm_dW7trf7UvS^nFLGEkEhk!dhuHRZs=q{qf7pvWPz#avzG997^fYu%`Ygy^I`<jq<P7r`e-<iW>7Gdlgo~)Pt9HQ9n2d3a3pJ-QVMN4>Mh*QE!Cf0jSfaEGwo1@nyff_h5sEpySJ{G<Fu*byi0DO&)s76{5YBHBKA9{CIC-N)I`(y;)suGUv6-gbY2rC|m?E<041Cxev_1dJW!}M<jlkKqfG`YpB_!e5zfU?n00K90Y6me4&cUFMb9;n-Cpx)7b2|E;?n84EKxClpSq>9);m6M6q*uK;{u%+Q>Dto>wIN#LaF6^d5kucR$xegAKA=uf^t9Lc(QpezO%x{Ob-|(7jXZJ&R%M+BJDgl_PrH%{uvV1P{uS`f=gvJbKYg{tjdWG|OAKwDXOuMem?ZHatYR!5l!bZe2k!I13zHaJv_93@Yf;+R(Q}b9RI5Ww$o+D)#Cm7`s=%9Xdt`%#kMWMI-Qc35;w4BF2Jkrb'
    b'?5}Q7!DbS_Hjw&Hy7KWMP1nWD)Almq)UNgs9KV&Ry~}7+dvQ*F?$G)?XVOlGSraQ04sQ1bAlVmeFm*P^KF{*h6foq-WYi*|IKsFpFGL#DpMS*0OXanS^-6bF@rdbtjDDtH;0!{Sw$~a&enh-zHye(SV%egj%xYN=UYfR`pRgcC6;(qC=1+`jqWc3yKr+4PgIu*#6GK&Bx7x5-rom?@j)g2#i~u*KuIRbwVt?iaMalRDyj7!&uMeLmJWRU4C(Gtz4x4(ex^<V#aeboJ4W){8NvZj=H6+P7?1cM#E*WpPgh^S@ZDq><KFP!mkkR+2#wLXy(ge#eMVQE3+}a;?f-(3*PcusKXXgV;%y>K+>o_4I?~y^AQCK{DaDy(=x8d#Lot=C`cFg4EkEpE84}j~m?eW6dS0IHmXnkTU?7RAHU$k6&>^7wzb2mw7U8<zuY7oY(W0oj5ntxEygCVuVC~xZj5+nne%DD<8TANoj`O_J--ioQ+ju%WG-yhUY4KD|VrT>DH-PI7d$IC>@oms_&`9f&(WnETRzDB@@oJ-?`MSDG&2-+zsa#}Wb0P<1HcSEI7h9b3-h9=i;*4^gNlkuy?0-$&O92U%$cWphJHLw&tp3;If+AXC6U%CH3j|{O^2?rZKVx#0~5+nhrh30jISJ=4=j4r-TQogSnDKOiR8<lK*8%YRsP-}MOi_n!};L?4^LP9On8L@kAcasgtR(6j}M@lEdb;cdNU>*cj0-l-N^!4kSA+O~8>u!~Qef8t(O^A=WW?OU}Y<%MkP9-{|AVTY6y5Hi2Fi!ijFGIXV?A^yG5uKP`{!GY?hfH`Hg6gxXnsc=<(5k)EWG4*BA%<O)Eeenv8lNap$Fcsfg_YQ02i#EdZJX>+zgfkf@?^``oFo7Up}}|c2)xd_KS~5%J`<2ul$yeKIFN^QY*>wl=yr5pbLG;0p0nJtR3yi`)LkPTs(e~hBw&823zp@^KTf-IG;CBJ%V#X=1D#qClPasoa8hm11eC~g&Xh5dvK*;=xMEnEnm8v#wlKy^F)BFls$WR?JJw(YTtY2^5kC`}{2YhS5UA#@MyJmruPQl5kfAeH86G$iHK;Q>V>G;dk93q@yV)Sd-1eB&g9kg<yBccV7Y|7M%B=<-7UcVByt5vsSw!wRyV=J;`RGE&m~-UfR325#5bf=)S}rh|7(M!OH{O*V5#cVTXPUFiG6K{k+aE(l<J;3Fe>6qCd(t$GlpePgDh;vD#kW6*ZbcBYV2R+^5XC%4vi^o)eT{}v#l_1G5?HyxVHFhNej{E;h_b8f13?_0LPp<^R*?nUZ6L;H?;B_0_*4=WH$Dx}e-L#c$nuO#279L6s^e*E+g~f=lz0>N*KL-ADxIo#8i8fep4)7=o_YWbVk?MMd1M_d1AO}IC%vo7-x5?^dnVt87Ro64(i@#5*MeTypex!iB32!J`E_|kANs3tw{6;be@b-d@Ei7YHwp+I;>*r(OdD@qSmK>)F^HBpNuK(e?$ybt#4UgDOGcub&jOz0XPP|TW?L`5objW5Bx5ZdlCbqVbPZH6Hrje2&Ygp~vDU#t<i2Yg>RxquZ7gc_LpOgc(#0$*=}FALw=JfNifsbwMx*?jO$T&e3Q6I^?pL^ry0aJ$w|D!YfSr6rJ_v#_F<of}%~n7q<`IF?yp{rQ*j-VH^jl*0S>slciA+}p>xLf0S_Y=Xj|*8J3fW@?UyV=HAJ&pP270X__}JLpz!mIZlDU=UKm)!P5%ohAKOG2HOD|eOe-QedN4MGvYi+)?)6T5A4J=+O2>&lTr@W)1WWIrXc0+B!ZSA0<6)czwWOejd#k49`5-53_Knla}{20WcoOWVije*JDS^uYALL#QNP)inY<5t!Q{;U_mCfa^?5G*74g>Ly5W*t(&x8M@@5_ZsRJJ*aslipeCwp^UquN_gg8lSRZC2e0P6Uat!fMPIoH#-K+EX%ZASWIt7|26T0Hq|te%E`%FFrjYie`xBxBpc~rZ#|5Kk&xBeqm2FJt^u{bqX0!(SqR|PO|lJa7nvnkuqbUd5~L1Hfg7cXEjz`1DANO)a<7lxoIrUNe9nbhc1%dW59Z'
    b')%A?>6YjjHIMpx~MIc~*Mepa$~eQm|P9wkTY?7Gtz334(M&s&T3u!|rpvJ>zi!{K9CSBSLo_=c8-Ro`oQ;lyHAhGe%4$Q_NITm1oC#1R6jE&mX*rqH-T+$(Zq`(9<;7;r5@lrs5=~CoI{W9vnSU^BF%*6y24kV-9c{1@UZP@$X>wTfY}w9a^tFUmOu`Mfh8eISc6=I#qz<Rrl9Gzq-i0V|Ja!?S2nO691LWP&7T>&!!gdjAD-tCeY`T?=$+IzB&7Jx_`2d#hUCTfW@x}ZDYr@xeETK>ad<qCD!_VTmo6@(!&(-hT%<0;rr|#MO!$4JOV~U!VPv<5tH*nah^nXXK`i<f39(oZa&%TS5u^1As}j^r5+c<y|#&2zn$;hOBgzlssrf-fhc6O0MEayViSIS<UmY#Saub5c_pu!Oy5NMK6+8fn<c@ib==|WYCpfk<z{_hh+_8im*EGm0VeO)2_cz;f!lH_7x;+#vklzI`@G~-2cDN$6a6TYz0E!)*M;i<=5^EzbN@yQ&o-gOysPkz2`!zvXM%aU3xLf6)iBP9nTr#;{6+lIKYu30O0)HxTO4`Kvc|{&ak0q?2N*k3tu_dN0ZFHkdM_ra`ng_yRYP>rzIAfJzm45IM;GGdx|6Qk9s^AqtZYAx61&sRSQwSq!N6^sC!z0m-2TqzRsC)?;~DphS(6he^&~BF)g}QMz0`owv2gLl!jk8Xa}>@w;3*?0U7K%nHdpY~yjX}123Y&nUd+aP#ou4@o7sDgX3HN8&7&?%D{>pJ(<KTSG4^QMp4(Aw?IcPEw@Wwi{go?AMP!n|ggA(<gIm=VZHV?A<2RW2#R0nC$NV=#1Mbdd*ZDW+w|;A3a+#!9lPVp-gCLqyGFDYaP3NaW2`S1bbELzL(sYdBntKCQjaX8#Nmw#u`NEj;UDCg~l06f@I&WWrATy;{5msrv)S@=PJV0ghoop63)H;78WN@Mft{KS>)4@jO^g>m-*{)$~veEUO-d0J``n#U#mHpes{%Ga{3)1MDJOey|wD%(j7{6s$FFm#un3~$Ao?eP=byoPiGOC@F*m*weL2zCJSFGa7S_cqlP8&hjpNQRum_XO8YhF)uw_d^?l<K56A0sDenWY5r<8$yr%XwzfGcG%J2ZDjFa3r)LD2q6j;ks?x3C2%fmp#yH*xf%6>=(}c>2tiKR2<nPLlrU;iK?h^cP2GPgG3bpc`uf#O<y8ELTdOyQxs#vdP2*Tx^o~D=T|qL-9GrnnQQ;xp&IbMbx%Xx)m;b#=vQWK8^)8+cP7T~>mhHG(A!{}F!so>Cs;2kkIx-LNO$u{8G`Z@J|74bG-daes>`Nmo18y{og?kJxOOdDj337@|BjI41s>V$)>@74h8}oDT0x8Me(N#d4AaHu250F(+@@|r_+}Hg9PQ&1-7Wp_7C>4E!l=)3lq-R5<So-xG`56|Z_X!n-VgoZRfjGxo{>LQEh-lI9t&<9<m&l|f`F=oifbL2(!);v;?$<+$a7B30ups3=sq=ZMqIF+1fEFP!8TbT1P$b6xR>P}o!!u{JS>2)JGZ#xpoBRudWVv|SlBLmvMKbmWBVN_CUcVIm><7%R(Jd%2D@NtWlhqoblQr_)xAsPqq64lTNYj5u#cY$kdd?N-SIJzq`6v4U8wwPB+sW?tWT<9sTZy$yzS(GtfFG5^%dQ8&^3&_ko%ENQugBQ-$d17X_UU+U`4Pv-TBi6XS7}w9#h=meTcrZLO%tNhEGo|us*v5bqIF0SR0AbP!;8z4Jq|a;YB#;KHAmT@c46fj8y@YXVm~v$E0NIaT!6Jw~G!=#nr8CbL?gsiDP$5i{KyncB~^qV&;Ns2X$@Use+9@Ve2${b3S%H1<+Pqgf;pzQsr|-F(86`s^>8y&+8#S=-}TiHE9&)fLgLc<2Sahis!mI!0E!>J1HO^)fF6a`0X?obyK!OgV?J`eyKE30Hg63>xhM&ZyNE9^vX;lXT8DZ#+bf*Uj_(VH+kZ;f4rZ_66|*cQ<32WMof@*f1WbXhTrV9G3=?DCck|FM=w`}6C~kP4rwT343EgI2K6*~?X&Ig!1{fOLjb?doIf^)u'
    b'ntv|>)8Fm@`9v6$$*6#)u5Dm)>g`Y()6&#(Br`aB$D27Wj@q#Z_Q`SkgJ0Y#><v7G;WKVRdIq)&jD(2aM_iLew!X~U@Z?T!7&Z!$wd;oks{{lhCK{dR7Po!JI!Ajb`_M6OG_Jtx|+T9&b5gDmTp2(Fb`Su^K5INgqfHCg^Z&w(OF<izdy)-@>G(J=8LlR6EG#iq{PI5KUQ>@Hba_Ae}4V)-!`%3be!5e?=U979qSdiYgsq8(9<F}p4x0DC?$ZTLC0uaTAg&>+V1+NtKf<hW#JKdSnM@9A4B<5XUq%Do+Rs1)9fvGVvO|}?Q}_Kzjd*Zhr}w?gsyOUDL@ygr)e=li8)}#BulB1PqN-mO}4IKh)Np9`cMa@af0zbRBAq7-X)IPjg3hSjFojE&bzkh5ZQ~8;T@=o^2LCOB3s>Ub?f~seB*z@DvoGTudx<^c>nt@+(*gQrC9-AN;I71rn?f9IZYZPs3!fO46xpOTxs9-bV`V0KM)QN_ab=#Jh{OuSJ>wVh>TKnT1!g}GMZhk#Whn6Wq=oIR(YX~&9CbS$pPK0Hg_vB^!M$kf$9ADmroSc$c4k|gi3hZ9?$UG<8b6LSjky5U+cEWa@F&(w1U@xKDbRX7VbU*RC&LpI?abXzJ1qQ6?qsvtuqnL=_VemyKC9((wW*s6mAdT+(zSNf45OLVXiESuhfZqROz0P@nh9!z}ZS{*o@nOO8iS<@@{+d^6wd?)rf9r9G@-GDc8f<oOm1?->z0s&H;?(B1ji8YJWIEY*S%-YC5x~7fifwb<+b!z+75~3irQfrFhV5iQ*-rniYuvAdS)#*6cOxhBWC{AU5s*`nihCx-OZ_t?M?N{spe3=G4z)%)YC-h91*X?=uqR*mm5Nm2pK|;DIHCO!k(X5Mau5Xf=PBDP<+Tn{lxi>U{FhL2R%p1!jdEuo+rv`Ef4`brN(j6ufTjOddBb(XSw77}cIH;za%{2kf4pS&r3y_tMQd?^*B3GchuQ6K!wkvzk1sH)<Yg@V8==0Z-I~ARigq7TVfx`NOg72gw5i!&<It?s<E$eQI^G&Y5|&hwEJ@{qhXtU-Ri57AU+v(~@xTjcX1%Re)T>T?mHom29?q*>S@guuCBGHmh#RRib%);db^FnoVhI2p${nNkxtAom?q=qQC|s8*?aU>46IOBO3OU|A4SC?tw?r@Y2KCcKZ<Q-H<qFQhAz`kUMpE76K(16-`s$qy9D<jKb<u`#f6uL^#ZOu*N(PK5W#EmvSB8)M+PGgijTL+;X??4aX4*j)mkt{N4OdYPQ3JU()w@^pA2b-jJl_JAv3E{}aw_q2yI+pQI}pvFOuRQOjldEXO0Bu{mQ5q1R#xA2r8<vlCy|Bhxkxg`ik)R~p9GLYK@Q{G^Kk7o2s`+DK+<;|QIv)7fi{hX+Eifp|@cGp>v`4Y79&8l6aSYE5DG&#PapiY*apzbKONpB=NlX?KJoKH8Y8@-G32(jFDK)vnnL;(d^^oDHG#r}JgQjhH$YVF>0muG)?z`K*t}_E)XWmTy*9@`%FN(Nvz<S2bEzzd^i-OFPlPDh)D6tdo%)yB{v|7N|Bzg3A*{Obd@H=uyT|A7_hn$u_3uw3~^?v+T%pZ1U#3PhyivonCa>`0g0MgTs`R`&1lbDelCS65%gET&r!_hMXVLs+fslsAB-Hrz}4Rc!gl9-;;1@#U}muy$6rLumjQV2%+G9GRpyRBCxm$0x$kE=r!I0E-*?0ip{9z$|o32%bwq@CJtUm5Qa~4iy{RTC3lnMN%sYK7S2oHFdCuCM~2oK%p#PhE4XA#&h^(%_>Qb)13l=*0%0nE5uCQ}k$)%M&fpVYM;(^vcby+NbG|xl42_sSVfl>S`t1<LnIqL^$MF%8{JK_BKA|-zkI$?i$mQ6I-XmaakV=9Qps{fG7L|js^gRM7yNP+|Ort`>{j;BEs*VYDx-C__WJy`64=-RVb6Z7i4JApEpdbdh5_WesHvUHc=cov(0CERxNrK3qbSg@fH8jAfHmu+3#F~YmOYw%h<e=~FO(F9$<X-3~V=f^3b!ZPB?n4nDp>#p75MOZV62L3>c>K{Rbh?3'
    b'9+{eg!sK^fMJrvZ2(Yll~g%n+yOf?KDd&`?-r%L4y1lm2KpJ=f7!FH773qg#*kc-c!%!)HN_ogO!JZf&>l)DltXAE?NPR$R4bF_Um=x_I1L1i*Uw~38b4;_r2LPdQ658gEU+HK9kl>~v*cuL){9jR+uuUGIzY{S|P<h$5_fjR+6$B!?b?oX)?>>S|pAh%9}VKXJU?j*EIhx20mP7#3G4(uK4=lJOHyFt$yXz^bA@=FI(eZl~{X>6{obIhQp%SJ_}z78#3-sq!$eT8>;h#<60V!=fsZ+is{1_);co?-q-zd}{ck^gv&7n4oGuDM<;DXZR(sbv%`U=Rq`dwiZ`dj-A}Msx?*%&H9jHr!9rU(RA7J#N;hJj^?Pj)QsUB;=srrLC@{Q^51j0p4Suc~24`*0}bt5vU!6KdAq;E6>(ha>=QjxysL4nSWxeOT1Cx##}Pp_yK!62%!#bNkV>Qaa{DK+-O;!E76nO&|R-+$iZkjUF^W^#=WNB<FgN`&cHCZ`XZ}V3=^3qMeL_PYG&wx%OIJCG7&ezPtBugs^~Ydr%xeo!`QGQ5hr*=+ecW{DdQhlp`-hbckDnh0D`JqZu4v0BlLpi%(Ug3#O^Z2V^GEwmF2|6&j(`tmxdmvI1dgb3hyT9;2mT9d?-iXZ@R_lJ`q|snx=9i==QhDm?+5RvV9^Ve$)l-TuyFSIfE<1!=x?z$CY+zsUK;F1=Tpjb6KJShK3A_kIpUoJ-p%Qg;zEU#QcbE3JmpEDC*rLFnAEXBiNHUXEb9fpVWlP_Kct9W}sj;2FP?<e?8ui26z*Wq5f-uE*cVY50sNxy{$3c;3`lh-yY-?zs^Ay4~iuqOLr$L>)24Tz(f}HkdmF@I{V*IT*gD5(*`jH1W{S2#i*OojpS{UjfsqC!?vN|rKa+VgI-9U+Z=z6O*<HDW5pcXP+SiN;THGd5Y0}`LCz(@5Dxe$x8)?k%s|r6WWM7;x=i^QCwy-I$eyU-u>{=^SACt?j#iWA+66~`Wei1_>D*=4kOmIbn)D+S$q()q>@Yr>BFi>HZdH+Tauq^dgslm&a=CP2dt*6U1B^5oL*BH^C1%Qd=K^M^;zn6ZIcs}E(45941I2N!<RZ_5%F%y+EUoCfO5x4i42ickGb(eG={MBhrEcFWUHg$-S3MufOvYMx>@6^=$8X0&Q%A#yJ8hg^b)qJoqEJ6Ec%TPRbS=H}^i!teIDzHS?M;H?KL1AkY)PX`>Y?x&mp0XAlV_QdEpeU?s2lvNJIhr8>K;u89sy2D|EFcjLnEv6D#+urKmsfG4viV4jYR!3yhSkm7`GWk7)4HAXxPm4S?-#n^QvgabSvcm+^~`N?TNJGw@E;PKr+A-QW=a^P+$xYyB3)9?9sje4HM8bH|R58g4|N8NmXiE+!2c?_4hKVMjdmzi+!n`Fo=Mj1B}5-^k4GN8qq)>#&hRLg*jPW@C`3<>T`;5!i&Rs1Br0Z0q5%Gm3e#cf1F-WPhc55!?KIK1n99ruvkKw$a+LB<b=V~0iqyA?bOjSAly5y$umC}@P`>pbgN(4|BZ89z}U`Ax9fp(ylk%ogdMz>7bH96_-c8$R_i;_)A<+!i&Xx&idz6yJIvKZ(d=7~f(N&zdq2<cK^!uoxL%8@?rK9#<}y#}gTavoV1Nkk_1HpTDja8f%C5ZC=~r#V6JeTBbu>ilNPw_|ZJxYe>kwPgy0ErmP8?85XNSuGl7<IUog`am7nW>0)>i%}H$6*)pB`c!hp(ZmIyq<q_Q=WEQo6IjgUKsA*?S>YLPKK5y$K9QIT^GF$Kc@jg_9%e%AaS5^23lrGAg{YH@P0B&FUN|RWdnXw1tKKi5LxR81Ovrn(on&*och@sg}8zh%%8i8aw+7uwY($5xmlZLRpqAL&@?!KNYODldH24-(Pf&#K)Sw12$h?nGGU4)6_rP1(9^qL_Q$?6z)0WaLjJ4fW0RjTTF;@(dQ1(-ik`b)0XUxy?sYGhbk}?BjUC=Nop_L@4Z=bWl=F+`X##ru+$my3S);DwhE*Q+;`CdJ;PN^1Ff4XU!W2*4IK<eqblD!f)^dBRVRE1H+mrZ5`t7%MJ'
    b'<IBzbq(ao?Lq$?K!-4;MUW=JHTn$SB=l5VT3cBJ}_JMdxhhF1$DrcZ6#EnJfU2;340oRi_mg?Norlv4;C;1w1m5kvTIKPQ?R9BgavTMcrlp5u`cKi;cQJ$6qAQP52>lZ91U4eVpWodMX;kGvb!?6E?8lMb<xlRV%d|}h&`}(;rv`zEAshkQ`f=IxYP<1k>;DP{m3GNb(n%TtR?#Cl5VeC&%DsqsvhiuZI1!wW!Dn{OI0}CcK9=uUNY<3*swK=S|YQQO)gMAuo{&?5Y3vS7Hv2U`@&keq~ooJfy=vzoGG%RPlLX&q|6e`-h8cHehwueE_@@9TcLAtVI#lkmp#?<a8;8sO7ub;rRufa!}0rKG<Baohy?JN=b3-NlWop!HhudQ472B{hep|>xtI<{C-k5#3c58&z9SC_zXup@K6JJ6HmleNtDov&WQ1w#teiT)9vZ^5^0dDqy58dK;fkxJygwwtc=ke7G=d!qKj_@*`LIF-Cm=@HOz5*<bQ`vGzg1tUR(RN~Lhn>F`5R)_F*V0P@G7muk|i#5O!A<O0<_9Ww#()?X@D`}1t)RK@bHO6lwzr3aT96zK7`V9>xfr-4Zf0h<kan1%)eq;&~t!PcYJWZh9>V7Si77JSqt#@P4mSYm7)ME2rVXZ%AT0qI`B>vc;cO<)me01^^6YOe^;cFL`@ov4pU61^z+lbri-|YGY+ETl2`5au$gM{ZM+Gcg|>P#HLENglfEd=z3V{hONVGfaKxrJQI@!B(!at?%AEMI7?KaQZ9b~xiz?)qCF@rQWAQ9m@4t1AyLE=2kv&;THTR)A4i7!c-rq>V5)#<~gby<Q^{Qk;n^Zz32(vu{or1xIh^Owqn<~B{l+p>`)6D<(cRg@l^8LbL*v^^CiaBh4DeNY%361_ar)ImSsuOnjvsaBEE)^Q+SpM3`Gj{L#*I+axTjBx{Hixf*>euOpoKDu!r?x`T8Nx3wT>2*jJok|3iD%|Q{w;G_AdVHguz>Uv20)<W+`?(oc+YNpSY`Z>?v0ajiasi$7bkm>P4e#NESRS$6Qra!fdYzw9A*w?p>anTvSHsQxBS4BtnODZxSCH4w86c82SaALIdd3@S$(P{n>$SCcfA@hU1_M<6<BB4&>>LVnKBXg;U<A|`Tb#D&U5GufN0k{LVQL)N|YePwil;H=sbriJa|S-kMECwot!?^&zZDsn2`<ET!#4E97(>o9&-&it)f6|ua^g3JP?YR76^jlMk1$74U|js+t6RyNlxO(Ogub}rlXEuow5)f^589?g9<;!$ZrLj!7OdNSbQP;iVTjpkGOOC4HzTqc34fndmE8Z&-18VQv?Q+6?l6A;*)W4bfI29b5Sp~@7p~A-iS&18VZn1T~s83rgrxo@)O)h{StqS8WhF2EIblY)n!w_%iOouVHZI;xG!jj=!;LJ6BIB-ite}pbW?O$a_9JI`Y@;#l$$pB49FCaEZ?mu!ciPEZgL@<RUK?&M`fm$GX5~s?D}jRB=rYEy66^YY|ls?v@s}L0n19Qjhh97QmbqMQPZYaK87{LrI<i6iF60>lo6Ld2ObS7-mTYu?CEErRG!0L06>fOz+*&)&t64aP-Kl!<@|h;V^YoDA@b3aBqf6Y52xHf3R9(i<-`0`$G5IlK|YpJw4Jm38|0!^Z<P%GFgde^$F9kdd!;7oVfN+4uqer~{Idr&FWg5)myo-4f2O^{>mDowz$B~GkcN(KSy|r;h9?FxNbKP)3zgK1=kNhzMzCUeHvyv_TUa8WJ%N2#i7WpMn}4_D@^Pj%+zwB`L&;mRXPO0N4Z)A_Q#&9c>ZhDDYBr=(WGp~lB|!S;e!q>?bLU#zmp!?%*0OO&Io8-I?t1S72P*NlQajFU{`^xt|Ekj7wvGtI6$q|8s4<%wY|YxhZ&!E3o#}RNZ(pDcKj>Ok9m+6^WTzm<Vd6}pL8s;zxm%ETJG*qvNy@Ipr=aF~S<b{Evngh8-7^zq<G-&F2jBAFvb!;R==6Y!XYQdF@<NLUv@G(ETvUi`4}aXbfyOkf(^Hn9yW+vnrY=un5eDzR`F#o0f4HAjL2JXYbTOgCd_5>G(Lf@S'
    b'dvKdr6rFdypE!FNzG6ppTgiP$&TMtZNlCGbsl9%N*`@4(5(BExa3{tiW<<77oTF{8K=kco^tVc!+lO+Wi+6R`26;W$SI|(zDO`S*otNEZsR%L^a^pjoTHaw)<4y?XO|}SrP4|FleAEoufwC<nZ)rH`>&Fi8+Kk;*PO~znxA6S|M=KVzp+JrH=?Y1C-Pn-n2$Im5x36ehQIVT3xfIJb9?(K>v8NK!SyS}oAR!;7!e~Yz93F7otN;K2S*N<)S28g400F+i4aUSt;=VrcvBYQl0ssI200dcD'
  )

  def _original_records():
    # Re-interleave the exact bytes of the original public NC1 records.
    packed=lzma.decompress(base64.b85decode(numeric_columns))
    io=iter(packed)
    def readvar(stream, to=None):
      v=0
      for shift in range(0,1000,7):
        b=next(stream)
        if to is not None:to.append(b)
        v|=(b&127)<<shift
        if b<128:return v
      raise ValueError("invalid varint")
    lengths=[readvar(io) for _ in range(11)]
    from itertools import islice
    streams=[iter(bytes(islice(io,n))) for n in lengths]
    if next(io,None) is not None:raise ValueError("trailing compressed data")
    head,idx,val=streams[:3]
    original=bytearray()
    for family,t,key,j,opt,length in records:
      part=bytearray(b'NC1');readvar(head,part)
      name_length=readvar(head,part);part.extend(islice(head,name_length))
      readvar(head,part)
      for kind in range(2):
        for i in range(readvar(head,part)):readvar(head,part)
      for i in range(2*readvar(head,part)):readvar(head,part)
      readvar(head,part)
      for i in range(readvar(head,part)):
        readvar(idx,part);readvar(val,part)
      if len(part)!=length:raise ValueError("record length changed")
      original.extend(part)
    if any(next(st,None) is not None for st in streams):raise ValueError("unconsumed columns")
    if hashlib.sha256(original).hexdigest()!="2688b98cd67cfa59b6ffdf36ed347fe770173f8dccfbc4ca9efe7630aea28ba0":raise ValueError("upstream numerical stream mismatch")
    return original
  _explicit=json.loads(lzma.decompress(base64.b85decode((
    b'{Wp48S^xk9=GL@E0stWa761SMbT8$j;2I$dJY4`ih=@Z)UqWd(`jixrl31%~2Xs16k5N7kuO}ci-Y%tB0)uc?L;GwYnF?h&b<Ah#siO3s$?0A7CyK067yIK>uv6XrxcDDGKblUE*yBs*Obh5+kYVu8qZlN0`Nq>9hDg=eFe-RYW6?7m7ao}8*hLicRIcK*swGTBr%ZrqEV2~K|BbWHJl?|w;aOWrn91K>=+CM>=S0Scb_;N5jE7#|sn_ht2Z6ew3Y-%;=EG)Q5n5)pStC8uZEV}7+6ODI1o1o@BiYy<Ic8GE`g&<E*3I_OlNXGaRyWf{^oEJ4?se*D)B!4K6HJz^@jQROH%Whsm`?J9Rf)X5)2`mzORIz*na}P1fQc~<bDrd74rr_TmWV<6Rh~G6g$&7uO0F{1HuD5es~p~@{R$%?(CZStR{l(SY<!qVllp>yt;R(Eo-U{?*4{9cv7FcIZ!io=KAM$<O$Y|tT`)eFGf!}|yij~K*YNMkH5@N(mbs4%IV>K+GJl~fDLY7S_);$$Nr$h_trJ_H<mTn%nnJqXqocNz!T7$b`v2%}SLZDIo5=qoQ_vBI_ogYe4~=5o?A<alE_5uJ9$)Usd@oe^_$=*}6le)8?Vcv@lQ0ikrQWM_7(eNeg@FArq*n%^liBkC9%-Nab~0BGGx`$mkC~P3Fs&{^akXe+LqgH!^Zo3BI0pTJTr`i@qKoVbJld}|6)VL5&Qtw}++4hpJ3MAWln_4f?-A)=kCt*FLrB<yAzxl(l#Y&>=(Nh>*lSPo#7P=laJSB)rlM}2xc?=yU5(r+Q#OZMHjaY40xDu8f&3Pk*)tuvq(eLLOja+qkLEfr)nXTk0Hm$Te=m8^=GmJ)6va+a<+z-aV<~ZrK#F}$Oiqi&)#;2WNv1ra2r!C6U&Xc!6Q?C}x&bDqD^Ke8ypT2E<7(@{$g7n0=WPbR|07Ml=&A`H$Pbp(vGQ$vi-I5l8UP^U{BZ*=is=D-M(@!wWHbK1$FM8W{E%y6j<c9jJe9o@_nhwV{T>999f^&ej?cD|t(%>)5YxkiBYV%*tvQ~n-aWRMGfmg{e+_g)!G5w}l>O!0Fqvz@!oTsej{oYP+8_;VZTQp%usJS|lM;#Om=0jg^M@|QzcP-EZ*pubw(*HNgx=x9Dx`)EI~oXrqC4n35vO*3CU%2Si}%mXjnnEgQdz{nG7|zxelb^+B^k7sJkt+;Yqa|7t^xLbEVd3MLN@dkW8ml03>7xvIb7fkEg@y3j*TDav*M)QX8)T#d(EA=BgkS(KcsXT)|&;rBpcOV@#yA{0w7MZm@5^(xrjNo`Chbkz1Xk{^+4jVDB%c@AJW`+O9ryoq(lr`0)2*4z>C}Eb#^EGw`d^oEU{H!;9S^gSllis9PjGHLIq-A#I9s4v{NitQz8wyFJjTk7Uli3%;-|*kp;`)8O~I4$~j50^eA0c^LuztY^wQe{zL;tqZ{M8ud*P#tAMv3taI!&|3x&0o{=3(qr8+!RS1KrLa8^|ifsfzJ->CIG6>4`s8oIwl|&V48@8tjoGrty@QAbx>)_sm_8UbMV5SB}IhDb}4KQG}f$H8`c-!7w3L<AKF`dtcu(|30s6po>Mg`g%C$try!dYG`@8vG+GTy1tX{o&IXcn0Ryz^>VGgPz*U1aBZhbJtXUADrVB?`>_Lu9jvPB_iIlhfsEMGGmN);B4r{S2<xu*tjLee93u6tCwsAf%aJi<M7?byPZ9ll9}eG5pvvsU0HUi%sITJO5fb-}G!9ekpJa?VVoEPp6N4DL7{w+dzr2zZH|fRkIVM$>WtrCF5+K`Xky%Sv-GpLmR&Lg(6ubI4S2KlCUWq-WlT1KUsRwv8uK;Z9GLfIol!$tUcH0?4W^;`X|ZLIM$4r;asIC&q~li+5-17q?PzM4k35puyF7yIV|#glR8zqQ7C56iN_JJhc|T))fPnZd?vG_rgMA4OH93b^M68eOJ(NZbVT*<e8$kE{;P$xZNdEyr;i+5$(KPYnYX}lLaFOzn7m+^<5!aQ1McIfOsj32X7M;2wGPu*{2y`-Sj`y)ut(ZWBDG6(r`-g-ZFXN9=>l'
    b'eA&Q*D!S<ZFYhQ$X4O{?D2BO|geikX%n1P*yuy7$NSdawKLcR+|TFgUc&{=~6;t&vewuKGkO6JQCuFlzVG+|qmi;ivi4H*n8WI+DAKL=30E;#<jt$+}JT>{3iGD$DII+1V363q$*C()*(PepUC`Vv{g2L^^BDMoS4^#i;zdYc}O@lE7_M?bOq7V}IKM=%#;=2^$Q8px5K)heV-HiP;mWo7~;suT@7V_AAu|BOpZyU{LZU{%y6Ckg?JGj5_%ZnrX=a9jK6*tGA5BecymeD%iJ%nnpGw<+l6IJ|YcCy_06_+b+1F>BT>4Za~~jwQ0$;$jOqx8S$6#T&uiBAC;W_f?Hzj(irs6(#jV&B9!t*x~kX1eB*KlmAR&~!U(*9_T@JIlJ01U2XeoLC+aBsmNwvUiqD``o&UD><mnjuM9^!;`^{_+7{8|M9=jp6oA4Ke^?<ZJHIS9d(w#`|mG?vpJPu1`n~KPn0Re5%5t^Grlb!fU-?WZNCO>6ZK{VId0YGP8cyJ)tq;jz01ux;Zzn=ojW$sh8SY=fd*hJXLh3cL+5L<m4?aL;4lUYtOiQN}Ciup6j$O;H)C@8Fms?U%{?la{1Sx~%&#`LuKr2k6hG|G_vE4s<th-c*kTLjVVt&7Vau+8nM<uLnaWhc{=FYOO^%F$Jz_C!^?`od7>+@ja}`ugzlSl3^}&1g;g_Ira}4WvoI#zq;Ytq#kav$z$(+eUi<nLURtbH_}GJXvRKR|{wCcx?MaE*tE4iv1VUyJ1PLONc>oUvx!^)!Cb~cH`Qr5iAR=nc8wr`6p&dVf1x-scd1>Dg^PhccsCtVMsP&BrAaOL*9EK2TZ(U#rZ?$-GFl!HNQ8pG6sOM;>}7B?_Ybo{aUJ$diWhKfNEcTj6*cCP(!c7u#@E4ZCiy5Jmygw99?38PeYNH<9W|ewmwk82n~()K~`3=c!xpB$Cp-d5nsAtoAEmvy6dkHP5K2K=6ANy2_)jyO#Jgl*as6is}aU3lL5j;fKNvIoH$a95Eov6F4djGhP6$pfPY=FnM^Ps&QJWIcK(p~v2T^@dWi8FSVB%btM0VAyU1hCsm0au4ZEI3WRxM3;FT}}>3<H~5Z@@u@;iNVu^sX<JrK>hwVYs2MgUtJB>sz&No|kk6ivRqqGc|^iz|P7MW=2LDXnW{%>=Q~ZE~p?%@k9FYf_hpj1*De=mYT#5AZpyxWHHLG7^|{$Tee&p6VtrxGrYtIbCJ$H)0gVl#O5XVcq3OT0&Rc;Di(y{5F8)u(2BBtXk#+lb2OS=5l+2gSx<H`@=1m8zGdnvwR>}E2bxJZLHE_s`LG%%_>*AM`xd2ocf0WU%O!@tnMJP#F^vPVjRsG*^42Q)$B9hS9predbC*QO^c>N6s>k|*YA1n5=UtxI}+)T;Eru%cE+Yx#DI(aWgR|!mQnaePk5s3jZ0pV!g&+NL@8GC^CucFNfO)JmG7DGoJe;pZ<JjN?Yd3S?ppemkSo-k?m-Jri4^N1G=aIAm{qVRKv+DOz@Am(Egt%#==A`UeF--G9E>%Qe3nqf5o76SDE(axCtoB84HU?sUmuA5sS4z`ze^Yb`#hvM)7`XX;842!O~2oVv|op4O2GgCZOwRw{=~un00Gz*qBH;if3%nuvBYQl0ssI200dcD'
  ))))

  from itertools import combinations
  from functools import cache
  from fractions import Fraction as F
  from math import sqrt,factorial
  N=9
  BASIS=[tuple(int(i==j) for i in range(9))for j in range(9)]
  def canonical_shape(parents):

    def at(i):
      children = sorted((at(j) for j, p in enumerate(parents, 1) if p == i))
      return '(' + ''.join(children) + ')'
    return at(0)

  @cache
  def forests(size):
    if size == 0:
      return {()}
    return {tuple(sorted((tree, *rest))) for top_size in range(1, size + 1) for tree in shapes(top_size) for rest in forests(size - top_size)}

  @cache
  def shapes(size):
    return {'(' + ''.join(forest) + ')' for forest in forests(size - 1)}

  def symmetric_form(a, b):
    return tuple((tuple((a[i] * b[j] + b[i] * a[j] for j in range(N))) for i in range(N)))

  def positive_definite(matrix):
    previous = 1
    for k in range(N):
      pivot = matrix[k][k]
      if pivot <= 0:
        return False
      for i in range(k + 1, N):
        for j in range(i, N):
          q, r = divmod(pivot * matrix[i][j] - matrix[i][k] * matrix[k][j], previous)
          _check(r == 0)
          matrix[i][j] = matrix[j][i] = q
      previous = pivot
    return True

  def verify_bary(forms, cert):
    labels = cert['labels']
    omitted = cert['omit']
    _check(type(omitted) is bool and labels and (len(labels) == len(set(labels))))
    _check(all((type(i) is int and 0 <= i < N for i in labels)))
    keys = [(i, k) for i in labels for k in range(N) if k != i or not omitted]
    block = {key: t for t, key in enumerate(keys, 1)}
    weights = cert['weights']
    _check(len(weights) == 1 + len(keys))
    matrices = []
    for row in weights:
      _check(len(row) == len(forms) and all((type(w) is int and w >= 0 for w in row)))
      matrices.append([[-2 * sum((w * f[a][b] for w, f in zip(row, forms))) for b in range(N)] for a in range(N)])
    equal = iter(cert['equal'])

    def subtract(b, a, c, value):
      _check(type(value) is int)
      matrices[b][a][c] -= value
      matrices[b][c][a] -= value
    for i in labels:
      active = [(k, block[i, k]) for k in range(N) if (i, k) in block]
      for c in range(N):
        for a in range(c + 1):
          multiplier = next(equal)
          subtract(0, a, c, -multiplier)
          for _, b in active:
            subtract(b, a, c, multiplier)
      for a in range(N):
        multiplier = next(equal)
        subtract(0, a, i, multiplier)
        for k, b in active:
          subtract(b, a, k, 3 * multiplier)
    _check(next(equal, None) is None)
    _check(all((positive_definite(m) for m in matrices)), 'scaled Gram dual failed')
    return len(matrices)

  def verify_tree(parents, certificate, shortest=False, ratio=(3, 1), tighten=None, root_gap=None, extra_forms=(), mode='plain', leaf_hook=None, shortcuts=False, bary_hook=None):
    start = []
    numerator, denominator = ratio
    _check(type(numerator) is int and type(denominator) is int)
    _check(numerator >= denominator > 0)
    for i, p in enumerate(parents, 1):
      difference = tuple((x - y for x, y in zip(BASIS[p], BASIS[i], strict=True)))
      start.append(symmetric_form(BASIS[i], difference))
    if shortest:
      depths = [0]
      for p in parents:
        depths.append(depths[p] + 1)
      for i, p in enumerate(parents, 1):
        for j, depth in enumerate(depths):
          if depth < depths[i] - 1:
            a, b = (BASIS[i], BASIS[j])
          elif depth == depths[i] - 1 and j != p:
            a, b = (BASIS[p], BASIS[j])
          else:
            continue
          start.append(symmetric_form(BASIS[i], tuple((x - y for x, y in zip(a, b, strict=True)))))
    if root_gap is not None:
      child, denominator = root_gap
      a, b = (BASIS[child], BASIS[0])
      start.append(tuple((tuple((denominator * a[i] * a[j] - (denominator - 1) * b[i] * b[j] for j in range(N))) for i in range(N))))
    start.extend(extra_forms)

    def visit(node, forms, depth=0):
      if shortcuts and depth == 1 and isinstance(certificate, dict) and (certificate.get('i') == 0) and (certificate.get('w') == list(BASIS[0])) and (node == 'cosine' or (isinstance(node, list) and node and (node[0] == 'sym'))):
        return 0
      if isinstance(node, dict) and 'cut' in node:
        a, b, num, den = node['cut']
        _check(all((type(v) is int for v in (a, b, num, den))))
        _check(0 <= a < N and 0 <= b < N and (den > 0) and (len(node['branches']) == 2))
        m = symmetric_form(BASIS[a], BASIS[b])
        root = symmetric_form(BASIS[0], BASIS[0])
        return sum((visit(child, [*forms, tuple((tuple((sign * (den * m[i][j] - num * root[i][j]) for j in range(N))) for i in range(N)))], depth + 1) for sign, child in zip((-1, 1), node['branches'])))
      if isinstance(node, dict) and 'bary' in node:
        if bary_hook is not None:
          bary_hook(node['bary'], forms)
        return verify_bary(forms, node['bary'])
      if isinstance(node, list):
        if leaf_hook is not None:
          leaf_hook(node, forms)
        _check(len(node) == len(forms))
        _check(all((type(w) is int and w >= 0 for w in node)))
        matrix = [[-sum((weight * h[i][j] for weight, h in zip(node, forms, strict=True))) for j in range(N)] for i in range(N)]
        _check(positive_definite(matrix), 'matrix does not separate')
        return 1
      index = node['i']
      functional = node['w']
      children = node['branches']
      _check(type(index) is int and 0 <= index < N)
      _check(len(functional) == N and all((type(v) is int for v in functional)))
      _check(len(children) == N)
      omit = node.get('omit', False)
      _check(type(omit) is bool)
      leaves = 0
      num, den = ratio if tighten is None or index in tighten else (3, 1)
      for j, child in enumerate(children):
        if omit and j == index:
          _check(child is None)
          continue
        direction = tuple((-den * a - num * b for a, b in zip(BASIS[index], BASIS[j], strict=True)))
        form = symmetric_form(functional, direction)
        ordered = []
        if mode == 'mixed' and node.get('min', False) or mode == 'min' or (mode == 'root_min' and depth == 0):
          for k in range(N):
            if k != j:
              difference = tuple((a - b for a, b in zip(BASIS[k], BASIS[j])))
              ordered.append(symmetric_form(functional, difference))
        leaves += visit(child, [*forms, form, *ordered], depth + 1)
      return leaves
    return visit(certificate, start)
  def signature(parents, root):

    def label(i):
      return (i == root, tuple(sorted((label(k) for k, p in enumerate(parents, 1) if p == i))))
    return label(0)

  def trim(row, check=False):
    p = row['parents']
    depth = [0]
    for k in p:
      depth.append(1 + depth[k])
    proof = row['proof']
    if max(depth) <= 3:
      if check:
        _check(proof == 'cosine')
      else:
        row['proof'] = 'cosine'
      return
    if check:
      _check(proof != 'cosine')
    if not isinstance(proof, dict) or proof.get('i') != 0 or proof.get('w') != [1] + [0] * 8:
      return
    done = {}
    for j, child in enumerate(proof['branches']):
      key = signature(p, j)
      shortcut = 'cosine' if depth[j] <= 3 else ['sym', done[key]] if key in done else None
      if shortcut is not None:
        if check:
          _check(child == shortcut)
        else:
          proof['branches'][j] = shortcut
      else:
        _check(child != 'cosine' and (not (isinstance(child, list) and child and (child[0] == 'sym'))))
      done.setdefault(key, j)
  def propose(forms, seed, limit=1200):
    key = hashlib.sha256(json.dumps(forms, separators=(',', ':')).encode()).hexdigest()
    if key in _explicit:
      return _explicit[key]  # Caller rechecks the exact integer matrix.
    f = -np.array(forms, dtype=float)
    norms = np.maximum(1.0, np.linalg.norm(f, axis=(1, 2)))
    f /= norms[:, None, None]
    weights = np.array(seed, dtype=float) * norms
    weights /= max(1.0, sum(weights))
    for _ in range(limit):
      ev, q = np.linalg.eigh(np.einsum('k,kij->ij', weights, f))
      if ev[0] > 1e-10:
        return [int(round(w * 1000000000000.0)) for w in weights / norms]
      worst = np.nonzero(ev < 1e-07)[0]
      for t in worst:
        v = q[:, t]
        row = f @ v @ v
        gap = 1e-05 - row @ weights
        if gap <= 0:
          continue
        active = (weights > 0) | (row > 0)
        den = sum(row[active] ** 2)
        if den:
          weights = np.maximum(0, weights + 1.6 * (gap / den) * row)
    return None
  def restore(data, forms, seed):
    n = 9
    labels = data['labels']
    omit = data['omit']
    keys = [(i, k) for i in labels for k in range(n) if k != i or not omit]
    B = 1 + len(keys)
    block = {key: t for t, key in enumerate(keys, 1)}
    pairs = [(a, b) for b in range(n) for a in range(b + 1)]
    ind = {q: t for t, q in enumerate(pairs)}
    F = np.array([[f[a][b] * (sqrt(2) if a != b else 1.0) for a, b in pairs] for f in forms])
    eq = []

    def sub(row, g, a, b, z):
      h = 45 * g + ind[min(a, b), max(a, b)]
      row[h] = row.get(h, 0) - z * (2 if a == b else sqrt(2))
    for i in labels:
      active = [(k, block[i, k]) for k in range(n) if (i, k) in block]
      for a, b in pairs:
        row = {}
        sub(row, 0, a, b, -1)
        for _, g in active:
          sub(row, g, a, b, 1)
        eq.append(row)
      for a in range(n):
        row = {}
        sub(row, 0, a, i, 1)
        for k, g in active:
          sub(row, g, a, k, 3)
        eq.append(row)
    nf = B * len(forms)
    A = np.zeros((45 * B, nf + len(eq)))
    for g in range(B):
      A[45 * g:45 * (g + 1), len(forms) * g:len(forms) * (g + 1)] = -2 * F.T
    for h, row in enumerate(eq, nf):
      for r, v in row.items():
        A[r, h] = v
    return iterate(A, nf, seed, B, data, len(forms))

  def iterate(A, nf, seed, B, data, nforms):
    norms = np.maximum(1, np.linalg.norm(A, axis=0))
    A /= norms
    x = np.array(seed, dtype=float) * norms
    G = A @ A.T
    G.flat[::len(G) + 1] += 1.0
    inv = np.linalg.inv(G)
    bb, aa = np.tril_indices(9)
    h = np.where(aa == bb, 1.0, sqrt(2))
    z = A @ x
    for it in range(800):
      w = x.copy()
      w[:nf] = np.maximum(w[:nf], 0)
      M = np.zeros((B, 9, 9))
      M[:, aa, bb] = M[:, bb, aa] = z.reshape(B, 45) / h
      u, U = np.linalg.eigh(M)
      P = U * np.maximum(u[:, None, :], 0.01) @ U.transpose(0, 2, 1)
      y = (P[:, aa, bb] * h).ravel()
      if it % 10 == 0:
        m = (A @ w).reshape(B, 45) / h
        M[:, aa, bb] = M[:, bb, aa] = m
        if np.linalg.eigvalsh(M).min() > 1e-06:
          result = [int(round(v * 1000000000.0)) for v in w / norms]
          data['weights'] = [result[g * nforms:(g + 1) * nforms] for g in range(B)]
          data['equal'] = result[nf:]
          return it
      w2 = 2 * w - x
      y2 = 2 * y - z
      r = inv @ (y2 - A @ w2)
      x += 1.6 * (w2 + A.T @ r - w)
      z += 1.6 * (y2 - r - y)
    return None
  @cache
  def cosine(angle):
    """Rational enclosure of cos(angle) for degrees between 0 and 180."""
    if angle > 90:
      low, high = cosine(180 - angle)
      return (-high, -low)
    if angle == 90:
      return (F(0), F(0))
    x = F(angle) * 314159265 / (180 * 10 ** 8)
    s = sum(((-1) ** i * x ** (2 * i) / factorial(2 * i) for i in range(11)))
    e = x ** 22 / factorial(22) + F(1, 10 ** 8)
    q = 10 ** 8
    return (F(max(0, (s - e) * q // 1), q), F(min(q, -(-(s + e) * q // 1)), q))

  def tilted_projection():

    def atan(q):
      s = sum((F((-1) ** i, (2 * i + 1) * q ** (2 * i + 1)) for i in range(8)))
      return (s, s + F(1, 17 * q ** 17))
    al, au = atan(5)
    bl, bu = atan(239)
    _check(F(314159265, 10 ** 8) < 16 * al - 4 * bu <= 16 * au - 4 * bl < F(314159266, 10 ** 8))
    alpha = F(9)
    c, s = (cosine(alpha), cosine(90 - alpha))
    sec = 1 / c[0]
    tanlo = s[0] / c[1]
    shallow = sec * cosine((180 - alpha) / 4)[1] ** 4
    highest = F(0)
    for k in range(1800):
      l = F(k, 10)
      r = F(k + 1, 10)
      sinlo = min(cosine(abs(90 - l))[0], cosine(abs(90 - r))[0])
      factor = -cosine(r)[0] - tanlo * sinlo
      n = cosine(l / 4)[1] ** 4
      one = n * max(0, factor, (factor + sec) / 2)
      two = n * max(0, (3 * factor + sec) / 2)
      bound = max(shallow, (2 * one + 3 * shallow) / 5, (2 * two + shallow) / 5)
      highest = max(highest, bound)
    _check(highest < F(1, 3))
    return highest
  def covered(parents, bound):
    depths = [0]
    for parent in parents:
      depths.append(depths[parent] + 1)
    supports = sorted((cosine(F(180, d + 1))[1] ** (d + 1) for d in depths[1:]), reverse=True)
    a, b, c = supports[:3]
    if (2 * a + 2 * b + c) / 5 < F(1, 3):
      return True
    return max(depths) == 5 and depths.count(4) == depths.count(5) == 1 and (bound < F(1, 3))
  def check_cap_seeds(data, trees):
    N=9
    pairs=[(a,b)for b in range(N)for a in range(b+1)]
    D=len(pairs)
    unit=[{i:1}for i in range(N)]
    def col(a, b):
      return pairs.index((min(a, b), max(a, b)))

    def linear(*args):
      result = {}
      for scale, d in args:
        for key, x in d.items():
          result[key] = result.get(key, 0) + scale * x
      return result

    def sym(a, b):
      return [a.get(i, 0) * b.get(j, 0) + a.get(j, 0) * b.get(i, 0) for i, j in pairs]

    def forms(tree, root):
      e = unit
      depth = [0]
      fs = []
      for i, p in enumerate(tree, 1):
        depth.append(depth[p] + 1)
        fs.append(sym(e[i], linear((1, e[p]), (-1, e[i]))))
      for i, p in enumerate(tree, 1):
        for j, d in enumerate(depth):
          if d < depth[i] - 1:
            fs.append(sym(e[i], linear((1, e[i]), (-1, e[j]))))
          elif d == depth[i] - 1 and j != p:
            fs.append(sym(e[i], linear((1, e[p]), (-1, e[j]))))
      if root >= 0:
        fs.append(sym(e[0], linear((-1, e[0]), (-3, e[root]))))
        fs.extend((sym(e[0], linear((1, e[k]), (-1, e[root]))) for k in range(N) if k != root))
      from fractions import Fraction as F
      bounds = [(0, 1), (1, 8), (1, 4), (347, 1000), (27, 64), (49, 100), (54, 100), (58, 100)]
      from math import factorial
      for steps, (nu, den) in enumerate(bounds, 1):
        if steps in [1, 2, 3, 5]:
          continue
        z = F(314159265, 10 ** 8 * (steps + 1))
        cos_hi = sum(((-1) ** i * z ** (2 * i) / factorial(2 * i) for i in range(7)))
        _check(cos_hi ** (steps + 1) < F(nu, den))
      for i in range(1, N):
        p = i
        for num, den in bounds:
          p = tree[p - 1]
          fs.append(sym(e[p], linear((num, e[p]), (den, e[i]))))
          if p == 0:
            break
      return fs

    def equalities(labels):
      out = []
      off = 1
      for i in labels:
        ks = [k for k in range(N) if k != i]
        w = {k: off + j for j, k in enumerate(ks)}
        off += len(ks)
        for k in ks:
          for t in range(D):
            out.append({t: -2, D * w[k] + t: 5, D * off + t: 1})
          off += 1
        for t in range(D):
          out.append({t: -1} | {D * w[k] + t: 1 for k in ks})
        for a in range(N):
          out.append({col(i, a): 1} | {D * w[k] + col(a, k): 3 for k in ks})
      return (off, out)

    def definite(v):
      m = [[v[col(a, b)] for a in range(N)] for b in range(N)]
      prev = 1
      for k in range(N):
        cur = m[k][k]
        if cur <= 0:
          return False
        for i in range(k + 1, N):
          for j in range(i, N):
            q, r = divmod(cur * m[i][j] - m[i][k] * m[k][j], prev)
            _check(not r)
            m[i][j] = m[j][i] = q
        prev = cur
      return True
    def solve(tree, labels, seed):
      B, eq = equalities(labels)
      fs = forms(tree, -1)
      nf = B * len(fs)
      A = np.zeros((B * D, nf + len(eq)))
      w = np.array([1 if a == b else math.sqrt(2) for a, b in pairs])
      F = np.array(fs) * w[None, :]
      for g in range(B):
        A[D * g:D * (g + 1), len(fs) * g:len(fs) * (g + 1)] = -2 * F.T
      for h, row in enumerate(eq, nf):
        for t, z in row.items():
          A[t, h] = -z * (2 if pairs[t % D][0] == pairs[t % D][1] else math.sqrt(2))
      out = {}
      iterations = iterate(A, nf, seed, B, out, len(fs))
      if iterations is None:
        return None
      W = out['weights']
      y = out['equal']
      _check(all((all((type(v) == int and v >= 0 for v in row)) for row in W)))
      M = [[-2 * sum((x * f[r] for x, f in zip(p, fs))) for r in range(D)] for p in W]
      for m, row in zip(y, eq):
        for key, z in row.items():
          g, t = divmod(key, D)
          M[g][t] -= m * z * (1 + (pairs[t][0] == pairs[t][1]))
      _check(all((definite(m) for m in M)))
      return iterations
    output=set()
    for t,labels,seed in data:
      _check(solve(trees[t], list(map(int, labels)), seed) is not None)
      output.add(t)
    return output
  def check_254_alternatives(data):
    E=BASIS;form=symmetric_form
    P=[0,0,1,2,3,5,6,7]
    def vec(*terms):
      return tuple((sum((x * t[k] for x, t in terms)) for k in range(9)))

    def start():
      fs = [form(E[i], vec((1, E[p]), (-1, E[i]))) for i, p in enumerate(P, 1)]
      d = [0]
      for p in P:
        d.append(d[p] + 1)
      for i, p in enumerate(P, 1):
        for k, dep in enumerate(d):
          if dep < d[i] - 1:
            fs.append(form(E[i], vec((1, E[i]), (-1, E[k]))))
          elif dep == d[i] - 1 and k != p:
            fs.append(form(E[i], vec((1, E[p]), (-1, E[k]))))
      fs.append(form(E[0], vec((-1, E[0]), (-3, E[7]))))
      fs.extend((form(E[0], vec((1, E[k]), (-1, E[7]))) for k in range(9) if k != 7))
      return fs

    def outcomes(fs, i, w):
      _check(type(i) is int and 0 <= i < 9 and (len(w) == 9) and all((type(x) is int for x in w)))
      ids = [k for k in range(9) if k != i]
      for a, b in combinations(ids, 2):
        for c in ids:
          if c in (a, b):
            continue
          rows = [form(w, vec((-5, E[i]), (-6, E[a]), (-6, E[b]), (-3, E[c]))), form(w, vec((1, E[c]), (-1, E[a]))), form(w, vec((1, E[c]), (-1, E[b])))]
          rows.extend((form(w, vec((1, E[k]), (-1, E[c]))) for k in ids if k not in (a, b, c)))
          yield (f'{a},{b},{c}', fs + rows)

    def replay(fs, node):
      if isinstance(node, list):
        _check(len(node) == len(fs) and all((type(x) is int and x >= 0 for x in node)))
        Q = [[-sum((w * F[a][b] for w, F in zip(node, fs))) for b in range(9)] for a in range(9)]
        _check(positive_definite(Q))
        return 1
      pairs = dict(outcomes(fs, node['i'], node['w']))
      _check(set(pairs) == set(node['leaves']))
      return sum((replay(rows, node['leaves'][key]) for key, rows in pairs.items()))
    cases=dict(outcomes(start(),0,[2,5,0,0,0,0,0,0,0]))
    _check(len(cases) == 168 and set(cases) - set(data) == {'4,8,7', '7,8,4', '7,8,6'})
    for k,node in data.items():replay(cases[k],node)
  def cheap_checks():
    trees=json.loads(lzma.decompress(base64.b85decode('{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;1nDI`&|Gn;JjH(66mg*9FgSfl(dRYrI))j=3EEQzxzO;1v9nArPF{D8`P^#h1kph%cdb!hS{}ME816mqTQtFE@`KTt2QD>V?Uh#b@#qTMf*>Xch!Fd<+_0kq92#eodesCT!ZN!Ad^G!WNcD5A@CEGvTQ7WG}Bq`y-3tpL_%aE@lT|jsUHn>3flj}JBoS*&VT|{VV^j8ZfU^(7$(d@P5Ru-v(_MIG`PY;kRlDttFnT;TIm8{wRfKc1>ACujW?UVk8|Zytgl5L!#XG>p{_`-Rp8k*6(hh515)xx)l<iE^SBNT3g&Q<e^Hn5PshKsa{p81YAe9kzTno9myd^1>}d?}33{03oBQZQobtGGaedlvU9kHsb{IxT-`3Ia^f}Hb;nv0i?yr$3sOFo)e=&O{J}q*WWUYfq8;OgsR!$Ih*@N}kX*pjrlZ#j_2@@5I>32?=%;F$m@g7N|hH|kktBzqchGQg$<>CtoIJg7=nR7khR38_1tjUUe&A;NF+9?1nJNmJC@_?)gI*oDTl&8bM5w*g5;**5r(zWU7XL!$Bgm(w<7iL7KTd}bwr7gDRoTZabq&DKr$IP{o+D(<7W9Qf=_DFaNLMp~QEX&F53-O+KiW(D$`8N2Rr9gC!ib^8F|LtFP`x2CPpa1{>Ex0(fS&loJ00EZ-ohSeR$9lp~vBYQl0ssI200dcD')))
    grams=json.loads(lzma.decompress(base64.b85decode('{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;%LS+7+nA@p1?-~LxDvFKZcp%hYR4Zv|`s1pGVwMZ7chZcln_nAy#!YlGCbCT}Em1?Z;p5&m5Lhe@Wga&IPKe$%VAK?o&BSA}}2QOi%qMj(EMh5nAHhYKJBgST5VCwKp<<2%|e}Jd61rex8cz?V|_8n`InHYV!@BSM;faSBhQ7&hN@s9G!eq;F%^TiofYH;aVR;qunaej`JqgVLBN}ej%4DXA+}uMzdi%NoOq7VwW1~Sj<_Qm2pEg9cvd3>GWxH$r!B1b&+><_m;rckoM5G=y)3y27-LC*gO0A^TPJ2Asxb9)$$d6wJCY2bFAJ<3Q`KEW#yICzgVR`VBeQiGNvO<n7)-vfwi0)F{<q>GGl24IA470C<?IY9q)c<QP03Zw`jGByrn){MWY7X*GkYeCMlPgvKDo*j!?S@;XjrBq!(LrqCA*YK-%d{VO@(`t)@N=HO)66=q`qI{Fb~`uJe7z*QZRoU%UI!kPfQ_-X)g;xWu1qz7yN?^tgD)jvJwEAlDfGA2$?0;n;srK`Rjjzg{>1IskR>q}mL&PWzbvf*I3LSQ?xoxtjX>3~nmpx%LRE&fxg>zT$Eclp(N%SwSFe$zaOQi!bo3+-uf4+%OX}O{&@7`HxbtYCTP>%|0EAJd?CTrB<!=ltX+wPuFmk=b&AnBs<y0Q7@OXd+1g*ANl^jLW&lTd+6(Pc4JZc*w1an+T6L^HgBL%O?kyuu898oJc+66Ai=vyC5`28tTq^cK&GO-<1CF>@}eQX>~<Z6Fna?>%zQfi1W@4w@+$h&>9iQQM$qfKGIrlmLKACnmzJ6ICV#JO-l{5WG|gZ1(Sw!*1{+^CMUocat!Z#eW6E+pL9^hnr`1x$Az`^XBbk?J<KsG$=NvO)dKOYa?hhaQwu_X*Nuxnyx5)E9bV=;YBCHPMCnrQri+FQGm~N{4Tdac@$yGKFCl$F-u}kL`sHM2P%KBSyF0XW~41$46RI$ncQyw4YtfdA(=%0^z%B$i5)2qo+)~P8Nx;}TZU4kpp*oupK+K1`87}4mnmITF}bglNmQKF?TJcjUMlq;5o#zEdtCyZh@SUPcG!TFgM-ic7(kybOOKP7c2l@Irb%yi+11Ik#aSYG>mUI)t(t||A0CeBm*n4mV%v6>q*H-+&(z9?J9AktxV#czAkRO(r&ofn;)0FVRkVh`Xva$y3;{t&r{2<((Ari$}At5eq(;MHm4p{SqELuQzONqNI9Q3fE-cSd#mI>il7>$KgF=Nou}p=K-!9{7^;0T9R>?TwBGN7v^|DHw~)EhWg%k8T;6xYK?}T(TXWXs?T|0J^`{kesi;V`=^rdl~U0_h+H%-g1syRE94xTIwG0R|E&la-qbJZ**W};6zgg7=GQH6+saC@0Lm+m&5|fFZ?VohAIBwQ-5T&Ul8{bX6uyUgWcN+d&l|hyv2HFnQg*t)j%1IZ81LP5N|Kte0t18l4xt>&C8{m4KZ+?n^SxxfKbxa{+Le+`_h3t83Md05zkOkR;RpIOi~|Dt9k-J;hlE?NBUypgQGd9Up<ia!i+(2RdxB`)k`XI72a8URf`{&%abhD4NdEZH*8~H7?W^CuPC($WIT=QMF!_DmV2azr2?Z3=BTi!hTiWsQbXXq=~VJjSd>u?_LMIi;!<D-)d~28c|0gI8qaq860L?#oh#I@ogicu;_-J?jEtCNmhw)*Suj5~J^H-~F#rS?`h4FlIa{&x%l8~1f7;fyD9IGTOJCtrgwNFGg34<`4YajU3Wx3_g!hdUA9(L|n}lv^Y<OVcXhgrGd2dS$9Qf;ZA47Fj!6c969P*#n;r&=3Vt;C8EQ#Uz)aoOmMCrzB79Db$;b-`q>t2FQc8f$*yP`YVef;9g0bj^Nzx0JT*IZVWpTIkL-rn6*y_uw*#2nb}6o)oBFoGitV0%t15o6TdD&>hBt4ujpeDfnUBHLd!f35d)!2rwONGbyQX_iE9fI&4p9rmyeK8xyVn@Wq`$$`)G+YK9x`dm$*6XaPClr54!%5=hnrpUGG{_~_&q#7Z&`|y9`ZuXo6R!p5KRzmYm!NoW$J9tZ*C{sJs-Dkcv-_UeXTu5Okk2>U-jM^P9;0!^SRtcoEFe&gj17@b=&QCYvB4``pG^ySA!<p3GELQ{hq`akTiy%ye1ESh_BM!;Mv^Z8v-sZ>*BxF|1+5ja(HhqY#b&VlfUWE#6(lj|u{p3I*drY$?y)Fp*;9V5Vv)&C3X5M(E>1GyQOeY^b|4A@w_`wsz&@yDjvsM@tEK<W|ovH{*y=#}BQq`hl^=M^qR|%E2SOOP^W$s!-(Yn}&3MCh(ute(1vo-zP(u1a<uyw;Zs8fegixB}>eSOK5E2Y`o`y5^yu_-P%wGqHF9Gk;b-n(VZZ)h}YP>z~UCStEzRyO+z1E|IWhs<s1Cwjiw{FxO850)Q}E7Cx#Y!E&lt8uHTyU|KcQ3Z@7h;m{l+I1LAJ=9xO>vu0MIPZ7>LAU+M^vku*IM>n<%fcF2f=dR;?nZKiQ`56&fbh(6f3*Hn=94H5vzq1n>0d2>QM{*!bSyJCxO!`cdaLsWqT#PVV$ULGzQw=mB$7Tx;Dtew#HX8^kJo}2OO5URo+6Ky<BQa*gUle<7$nPu6pM_HMCb&*z%RE|v#?M+t)8`5vwnYtau<Poj7v?%D)l?7X@{|^?7ZUUo)u-SS4Xvg+jOtiKC5T6sx}XrgdKX3%Qu1Af~=}-Ic*N!UW2p}xIHdyNbh3wt9!DiBA{G+sS*4>v@2~Ef~bFj<%4X&Ew!dZRnGgEOg5;<)6pkyRNvM}kj~zow|EGvHYoe;Umhz3x5zmRqj=@Pcv>R;)xzjC;qOP~@72@ufIq*Kh<O=VOsj)7W%TXKV5aAMn@P9mH{f^PG_BLdcNUK3+`U8Iq8chRAav-c?L>Qe@-m+I5`0&Np-#;*PkPbMcuGFv1BOo0bEeMm@F>O`ao_|GdMm`7*AbqLDC#bVKV8?&H7fRaQpKx2V)_YzIaW)YZANoD01l$4@ajrvWzU>sIuanM2mP|^qjjgxc-hCC#L#_jS0e{b9-wwmDM}$Lwfk2<-doqx;Qbyi6`!%g?j9t}-P9;clurB}de0w&wXTLxQ2%xn7L~SGzv(?`F=SzpH@!vxkBrdr9o@5VA=GKibUdH9Xscn4si0>pP+~ke!&zQSKYC4IivqD~7eOc=m02MD79zSw3)4WJ5Ay&4tw&mpvX8KH!bkIvB7^Q<q}VEm(R#aT@JM+H8V4v|pW{bLi5=%;ou?RmjaC%Mz$Ou0=0AC@1?h?vp^In4K**eC;SO;UbIp555iqq`4XiGiKI^hB2iNr9Y}!RT);pW#(<$X{Tw^GiGc=KYEmq=#I_zFz(<*2Mj=W2l^o-$VI!qa;yEnU5o&TKZYpf_$Mr*7gMK~6i?!Eo47Qt=pPhX~0Zvt8VXvz2$QQcK#MboHSiJ$XbWUf4O3fQb!aXPsWxC!@ALa=p~ZMUm1cyw&<%ZK!o*BRfM)>Jb6plIuDGkH4XFIy(i1qgROL*|ysJYJ_YXcts?`A=lL<TanUEnNy==>%4=q+RU%5$ILt3lcJo%$oxDlSPpUcARQDNy>9P7{Mj5*Rq-4pa+!j`74$WFUOZwA=&@z4uf$TN0-X<3a>`7wqKS=F_)}DDt5ZrilPT`c=(w)5NqJE02^Gg|E_P@OH#g5@I485rx`u?k`*3jQ~?TurYc8go;maHi5o?E`>qF*$`aP6gbzl;cPz?HN-GLI-5(0l2K(t?#Vm8+#B252vcL}x499k{x`4maYg;HcHek)qt6oMOqtb+tmMVe@-k=f&c|*oh*=MPT^Rd?zm<Fxak@rCR0!0B{X)fe1>8tMf(~X`|*JXhfSIO1WBg5G@wEra>I+p_22`Svq=F+~JBE=y&^amOE`qgHB$h71ycr8pdDVg$kyWXFVE(}tN>*bsPh8y?P|F`B~gay|$!60f)7g60c^Fg1OZ$S>`>RkniP|BH_&DY5YIGbGLEZPE05GS5Zx;ltmgh!SxbyQApCbpNI>8Kuk5Z1D`ya9qh?r6KnlVi*7zTDhv9@dIBG#b;m_;d2?F>j~Hi;^Y|Z~l?;`F!!?#cm*U(L<BkF?Zx?sLF7i;_s9z7QO+k0@1|HL3yp(yj4;OeSsHOJo;<CyeO8|_W5zJRsb~M^{~tvI?G?*JnR$NNKmnz&5f;*h(z$-bTzk%w;cg1$O!WH%>@`Dp4Di)^#uCse25(9WCmFP@M^fu^hPfuZvBk44&10MJyD)P*_uc8!W?qpvkyza1y(38$dAXe@%?Eq4L20KHLY3k>5cxrOYQ;=zDB+34K@m-Gz{6a1;4keRrYfrR7^7=zL<r1co^igZ%%A;pXX;Q+9^&fH@mcCGaNeI-1?$$)O#ift>?GuG{U{qE`zx7Yyl5G^XuzH*HfgUuQ;z}^d&c`q>Bhhq-KW4IM_!&zQ%P6yIc&7q#%7YIVHrc$eRPbD4xrGq9_sk#gP$A9TlEQrzQW3lgBFbmT^4@8z?MBrXo7{PiYDeM64)_3+gmE4GE)*9sEA-lLUbddu>H@^1HxE%1cQd8C^KT81k^EE-u5cqAO33fKIkY*}>x}ANU<;XTX3m!%Y6_aah4Sr7Q1=1S?da`S8h=6?fa*wa6E7vl}rW%rAkC5hf~)9GZr`TN&GF$Wpu16^3S!(=8K`s2031li##*Auw^w$gr~#b^X&=FI?R0k{eH?xKf|LEAB@|4QR&6=)O$ZE(Fu4IdCINd2Umr7Nqu14Waq~Kbz0J(!LiR15&><5bv)u#$UXCSK=i1C=|awX?P^c_^MD0Q<B(POIxYgLZP(1{y=wOY|iYp_$5jH$zWTU2+sZHijJZ0Q5K2#g!yyJkm?+^={#Qk&+>;PW8*ojc9LgF9!}rhKC-xYutB&fAL;SRKtiJ69NJSLJshut#`0r5D`vS*S6&9%>t4N*4P1rWTgq8phwagVRO}2bd^n)#`?ZNEq0TatUks33Y9naG^Qt{`82nB3id3mdFd*U3$KT8KnG8RvYfmUsWKoJCJsA$3cA{!|_;*c?>GZ<yl*h^G^CdeaYF#z7qC~DO@YS+6(mr&kkd;hQ!<LOySrqwHytJgC@E6^^QSJ__MtGdR(28;0c5>d2m?!1%aOKAuTWyt+4=+G1THw&Wj*=e?$f4Eqs*&Ey1}Ga&h#-t31sM&7^fQE*X->!$B|8WP0GIRU8`{9*t=-zS8n0el$YV?8OghxF^^d|H2cp{JlKrAnN5}DNm5$Cy74Ujs9Ly!RDZASq;W{%YEl^lh8V1{%uM4XZ<6$)ZjfD<mil%L;+7ye+oa3fF0xmGqTrxEqvgNXYP$oM+`cK26>RiAx#W@uL5fJlGyjycw02ra5z)F;IhN2UPGPY}j%0bzOB?RD9J@MYwfRWSt92?{&I@zP)8wk>(JEwuDTj4}s@O}kaZs`MTb>a8?>kii69^eWr?8yQYlMhIjrJYjcba5*OBBBy~VRnQ_LXIgHwF|aY?qHqu;r?W8y@Q*k-PXvUHw1Dw#5?N0>#FHI%M2=_!jhR-4TxLOZz+8DH)Kx`!Q3#KqGE?{JU?Ty6N&9*<OUtBH)8hbH|u#!nb8Tn^)BD(luQ%`d20*Y4~b(eK945caRO3aGk4&daMM8B1^m2T%h;6zze<5msAD_Y88sYs*tZQwO1mJ8WB#rxUb;O3**2-(wGYpfakw?VJYWL{y1`9A0`x%*kaLL(a{hK{6^-Fhzv3p3l9U>@U)d^Q0x|p8fg(^0{H#|R=GDBRfAZi}ZfxRBBr{NDya^E&Z@MujJHB79gP%u$s9pYf9-+%1v#5>5Bx9-}Cr7Gc^s!JOZ50-7ck7$r1{D8kPc0xO&j0bRETPX-wG5q4^&I12W{t`Tw>Udy9s?BL-DO^}0wP*U18iwd2G&UkRAS8BmpIVP0}F?0t}{2r;PLg_#q{Z?3pAPxhNnz`oBhaO5RC-n#(n@SGdfzxjKpP2?t58_!w#srg@Y(Aij*l2Eq6<0$wREc#(m2p0vW3@&~&I6b?7xnn~_7eos8@rwI_<HNp9NI%gzeInk4olSZKvCNNDAzc1vM<#meGMm8~^hEq9gA7bI{PLlu~nmHS1UdT2jjf#lz<5jBK+RL|}YQ2!m9XvmcS&a8rBPxtWN+4s_cdn?-iInH$d@4W#Bi%LW)7X#k-40G43o(uH&D<8>5|I&4<ZYm)Kt^1SonFT#Aiecl#YwN>fLu`JR{^(JHfS9H3_|2so2{ypr<RM)9^fK2Zz$1CnnUlnbmAPy&G;q*rg&A4D#|m<2omHG!@afijx590(>H`B5jrE^>xJj)PY#KFeYM2RfUd$!fA6jiccQ4In_zett+cbsEH-w_>P<pSz##4Lv<FW}DJHEs-$H00kU>KapLQqbhsI=O<lk$X0WCj=k*;o-yFFX+`sCv>kv?tD91v=mdNqj4iomyehGhw;%OzE(J4B0_S#rIarR<I1)UGpq9TZ{?sPmuH0p<?mNjV)!79hiu~lNGEmzxX2jefDSkX@YYA3%f3bo*`?9YJ%jiMnP%AeZcD2e_3GiB9cEPA{T==+7gTfAd`5rc>SapB9`#I<120i*4V{<K5SiH?XhHr+qVt_cg~++w}#+2#ZZpr5ZgF=-4s2fkpsSM3)9Lsap2Sbp`b+;L1}*PyR54{oQE&x6a#VgHmCO|JH-}IDpy)?SD4hKk_<ie&^r%O*1HxUNqaMI+&o&9+EzZMExke@UZOv`y`Ems46MzHzPSuL#k~)+&N4I@8eCO<tG}PLDO@!%Lq-TthXBBNUX-QdNZgN%ctMGe)CG?1NN*y%#!MMWrD-n~x$-L$?%M;0yzfSiQ+4nJJgNY%O5NGYNu2ond7ATD&eP2P_DXZGDmoQx6*ff6e}<BvK&Mq%;2--6zaSc2VCW|_cUm2l^<{|}Ov2RDZk|~+i@$*)5#I-McFB|hoCA(Ja)jk;M2~A=js?uM&^X<a#kb3ms;WuFKMr{7RKXL<AOX(7DsAnjRfXA>XJT}@Pz(V{2xc#>D(XR+37oe%aW<6U3p)rc{Tix?!}eo`3X~@!Cux`;D?<~c{clYPNlba*Dw<&ZC#{)fuYkWNtmmT%0&2#g{gaj;ZMgNM{4QgL7R>&COn(haFJE&weYTIf8T25E!lv-F6ucyS!D6ojgYyR%at6_)w~7%LU+ga#FROste#BfHD_!1QY7%&0{pr;X%9?)TyyCJpN(%XQJ}UF!;&Ov0DxE;4i`s_q%_CmCS?4M`(Goebmh>M{4);o#!!BfWT>3EyA8($`-i<hEb$2UPnH8gTCGkMtBV6;Zr=%<?Jizq;bC`ChS)S|CIRP%LzTbD(O#TYNJI8xK=yhj5`q;s-RXg$BUGUInMmt5D3$YQDGV}CwSB71%3mmCpG&$0T+aAmH04nY?&UBg>oJv2rR2D~RjG~_gnE%t%gT@bCNgKThZVxe<+CJvW$v65{`M`J8Y4CP>C+dRtAEA}C4VdJ8f#rKl<9yxq@YE5z<kOh0Y=j=Iu;)Kpg{LJg>Y9ambv4Oza0z@BSkx%W>M6U^kLWkBWmKt-`JNO|eI63T>%>(@If<Sxi{U#f2wsg@G{-P9HC~%&4>$ROK}V<b0W`RnO?zZ(g8AMpCdq`cy;Rvtgn+!*I0?(am56hBSf)kMp*J<rGp3W(+{D^Y&bPPqVLC~x4Rz-62ouAomnei8D2g~8wNu+Sod*0Nn;quTwah7CjVj$?jhEpl{TDXhRR-#|!R-DyLN15r*q%d{y8+PBnrs#TUV)=lnB<yxFkGbeWcTA+n<bm|mTm-mWajT+gW!smKJlm;yAsrb797#}-*=i;DCuQG@#sD87X^fd{aJBb5f0v^=faLhW@ZUBHpgh=pnh5d#&k8n={CCPX$=E3NzONEMv66I|Ig*}z9rzxfb5KGu_TVVmdf3<SL9*$)N1o2K;Uq|*7_a?LAY8+Zvy5`EB$x#+Kja3B1@5`IXPpi;+&v7lMpjAher&I`Op!XMN9Lu#$QM<yQ~?uXHo_(h+6Q=<6cl>#dK(k#hx3oP8%UgNaP<RxSPW`6H(Ef79)lZj}6j@uiD|iYhJ)xr-0!Y#D$Pd;8L)qwt5z%WybF~2((1)f^jTxq~gzLyT)o`9|AB(X+y(+4jHG#ZTW^kk9j<A6)*oqvCGPWVmF<14W~!M(Mq20&Hd|DeDg&?#K(Fl&C3G&D5xg*cfaCQ*AK(&C#iz3iZ4RqxQZv9^o=Ox$^$y5UC#5R5?%W@g-qV;Hrzt8?QSoBHd|wEf;u1m%Qg)FFZDlTKyZii^iC*vW1~?E-0j=WE)ZWV*glx<?K4KHwjPqzQ9N<JAZ%BbrWhD+!Ix#cqw?WlkyPE#{m4DmA5u&+G(=<Fop=O~MPU^_GK`5z8=PdKUaixFfzeKrp`NDyoI@oeTHGiydiZY9S&`C(3sX7tr%FZ}1xcm#;{mZR@Sglr{G+(9*9Jv#0-PB>Me>*8_rRU~{e#A!*c_&GaNA233UF*jhcPH09N*8|Fw&~1b!GxBi;t5+@>Ei&*|>XqO)TfB<W1ro5Z%)xd=SsNbjmq?VUQlVWKLkM5CvJ?*dF5<Ner2vk(_|<61n41$i7xU>db9q(Lf{u;(9f`K1lpA(3Ub8K0#DHeJwO-FZMRipJQ?);lQGexlevk0yR#Yv;zyk!X)8Ty6p94j~@D>@9LUS^eG|O>i3Lrw@u0_?jt2_IwVBKAVMTsV3UjJ`@LxqY1?2=dfK+)Zi&>IYXPQ*YLa!1aV;)VA&DLQ*V#kz41j?hFf(~59PkYgSm^)DX+D`)2N^%*hBpes>K%%{Ixw;uo}P{#h&7d!m~&d?Lhj~6)YIv|&}lerw<sN1+!NUxMD6U+oY{_58oLMObi#=ZZtaIFJ&vzQB%$Q1Y;^vuwI5Be<HAQ=gwztSQ<le%c}f@x-CI7LuS>1j&ILmON9lS*#4Z3WT7rUhj-$uX5WTZN`lwmb6ue{aM*Z=B5kPqDI_~`33My)p^JK`Gb#0zI`u2J2`%~zu!qdJz{1T`j7`e!dX-XK&+K%JbX8MsY{fry%*C%8peupYD2TNQJk)pXgKxQso^5syCg7wW<L{y>>JFw>Mhd!G<B3#+8s~=qY9FRuWC?mBx#^6XEHsrkBoAa0FdMaMq_4L1obvJNMmR>`KKIW&czCoEFl{5~79`Z!*UH+&*$XpN9OsDRkQZTt8@rwq44BNN1Krk!xN3`V?;utrX!o11<3G!6(pCIO=fyEz<BTGU-#nTxp`HSrY@}%`D&X!+SD?f&ZktlCn0>Dk_&va&CD9&n_=nhuB(6lTU=E?=6*=lY@!LP$afJ>&7Xo)o(Za4kauMH!R!$ZT}eSs|&&7Spl?p)?1G>a$?ov_FF@D;4qIlv$viF$4vl0+x+3>yc3ZQ4J->q;>g@_wQP9I;n0AMLJ`z2(6S`q4?&_f@^5U8`}=DIQ4a^V=|Z$vOctyDq_zbeGhay$@dWzCSuYU2#6Aam~I?8?jMxg3Lg86+HLA=CI5Ise!s3<qdkOwT*`_oAzi?P0`iYD>4o(7m)5~f4bc(^HqcvB85<KuetY+Dg<aHWR6o`;iOkdmi{gV3S*J;ZPC6~#UIT({!%`uq2-HLYNmSmhhDIRF{QqLciD{0c9oT$|CMR;TNf+90eAIj^^L?aV|ir0cb^%=0<UosG7B!TQ3z<BW3ln2F3}yYzA;<Fc<B@BaL_+ecAezAN}>y|G)_N)qC4CE_GhH%3HGUI6%37$ZD$WMEBi0kiI!n5*zJ%E<A`5lx(V)}=1imCs{>;Z?!%3iU<mfGt@AM6es6nh1OJqVkWZ-pXt}+%@_KF4+7W}t%^ZQX+Z-(}QeJ2wK`3ZQp2Yg_FvvQze<F}BMcW|Q)W^t;elg))HT!C~Ti~bjy(oy0G>(slXaC`B9j0rh)3<BBs>!EzB}!aLnc|q$T}U~m5a7XJXU8j-hck*~DGodT#sc#tk&p&=A0@428Lw)?yHs4I_$b!9M^!NF!8RsIKD1susgLp$u`n8Yi=_4EF_3^tZ%#bqqsYl3N%uoK{y5(29#3A%&H2ApK%QeePl(sJ@T=T!;PQLt_^2<28)bsKe|0(~2$ed$3noH>@4~{nK?qW+)X-d6jHlw>@*iUlnVo<u5{@Pmp6fQy_cLqB0WsaA|F#-(i4xa`IzI^Q$)h1Q2#JL8;J<V@$4VKKRyBjLKzMC%l#6%nKgd%qTX%Csa{E!wUoP<{nHL{O*xN!CfuyBDQBYYq$hGAti`nu`%pB0)iEPacL()H$l(JH_6n(plND=@p*>21>dZyu1oyospbjI%LS+4e>o?8;-)*r-n-i4yb7R_kb(wR^?1{K#kvanVXEblk?W_IAe{r}+!Y0&VP*qF%L3N<Hr(O{c(z94*WUj5D~yJoAVW1z||F6=;nG)rT{pLQyETOb>CC_oT7qV*>coYJ2F1Br_%ei}xVKuI?QC280LKfYS?)^_QnPmg2P5RlGzK<+(8P>3Y$YdSE52h)=J{$|XV>M^M%08ktZ_VXx8(kt<!@`N<ABF(29K=0FA3-49F@3R%EBw0ad%d=i@f)_D;nahLQ(OuxdiL;)Af*v|pgduCE4yYqygm}n90-~UQ$FZ|yU<1W)$zEJ{&X^z0g?sk+0~2brKgXxDp;8$Px3``|AVDCyV%N_R(OS{bsse*+NQRlG^#1ksxc(+s&gWqh&$TkqAjgF1NVT73@`ND@(al7jeAe#GDBiCVgqdpPTe2{CAL=*CyQKgm(ueRCR^X)p_f&8+cy(*22KKG28-q2btStj6wHxo~IfyDHgaT_vHZ%A@YJSM`z32m)kI$Pj@>Xsc_FpD(@^k9Ek;ky(wuZ=YIfn~m^N~*$MM9c3oa95(G&9D##lV!Kf?OO~TVL<5Zb6%Xhl5R$d<IJ$ox?y2VL`-i8K#}H)f>sXyFt;<ojlzw2t<(_db175Go@Qt<`)Amjs)Ll(wNRU?rVL1bVaK%W<3RGP2&FIR(?Y+9EO9fq?5{mUOz`aoZ{+qp6&x2f_x5XP6SBRQj$tKDL5J5E+LR>vwm1HPw|55NTBjAm8MMN^-^$G2{w8-@ndmiff+mnhImX`)YC4$vK5h+LvX6TY{H~{G}}Xx`RnEgeFsk^pjgix0OeTW8m`Q7Xu7p(d*8o$dC9nFpzoMo08~9|(4$xUA${KuvT?8wbF^bCf@Ym&i$rB?oBN)r_VgCmBcy{N6>#^vYB2Ddn>=ffryUEGB&v-b!P-m6g|H2nW9Z@KeQG4t;X?w>t{)v(c2kw=E|Ekdn6`QwLirjZ>GMOkm5i`M9s_Y9KRYP%@F7n6y3s_P9^8$siHV+=iN`RsBm`2xZ97GrTY_-J!*YmX`086qQ}-tYZx*#_)1^nE{6AegCgsB2DbYR7P^+af9C9K07Ex13`T_@xkc6zZuGss*3Qj2a9N8+q<^@wGcI{mL_fBpn?02e<Pct$M{D<icK5^HDZZpEarl?X%+0glo!8qsV4@S_{JtuDh%fnuV*WsHyrHmlzP>CV+<yYRA%nESnkm(BC;Se$qyU_~ACZ{{wGQ_9deZY3?A2sG~V$ti*(;+2N0AN%{UhP|L*l9+hGu(km?D_RFQZRWXY&f4zdOrD!5amBY|HLooaS?+I8#^WNh<isA4~l2UJXyq3jw;*Zg?8R$`k4LirIqmM(>^8SCW&XGjVc!Zek>^*kPt~U#X=TMVAfDZ14R9Z$Pvs1o{;Qh@R6yOP$C175o9}&ifgQlm^Ubt;8*ioy%(;4S75t<7{gwch_TLZ{^}_JZb@Dzz}xPpmg^PJA&Kah0<~x?h>qdMS#^<I&69lc0B=d_Wm<{TNFCfx3WoWmPLh-xLps&F{W;6HsP`@_aZ_}Yq7+$i0HIN7Yy&yHe!E_mdtlU_&A4|~F4JFgH$ku!ME2?#7*Wapl(Hpw)4pcmpnFI8xUQ@HtVpT$Qn3?F35xTxV=(~0mjwv!9Azi+*Q0(O@#|qN<5;{#n?WdN?pSms!dA|T<}Y`R@h)tC6A_BzpEYw&?eWwdm?{c?4XdQ(h*~>Os6u%`3h4+SUP&~sYnn#A&qW_U$jU%_q+CeBycIl%UZDdmpq2*VQ%l6Dk`&98rdSer!9Nd0tpJ~?4!(wSedcvkssqTYC=#gf6P5VE7YHVj;+3;kyin5qn8e<|bK%~mU913x1au!OmU0P$JFM3a`ZK}eW7GY%%Cr}(uzPi^-Dn{#?~>HSD7Pe5C<YX4L;XB=T3T(O(X6u++8by98mJX6=WBeDc3vXgyTII86uc^a!<ucqz}TGoyX}O(fUJNMm=?~Wk{j>%`7KoS6gD;x7e3Lkw3tSp(^$`5jvDB9_1uy#+Ps0I)s~=H>GkRggvgdqb!2TnZ$wENP=b>|%z&sHy(Rn8ljpj2PI{=2TMm?gc6l~WdddUY=!^K+V_*;`En-tzCr%BMW=LdhCQAm?%lW-HN!q|+(MLz-^0XA-c1TM>b(|@f)u~2w3O1CdIDL+^@}5vYgEPq_$k+^ElYeluRlX=)M=6>u1{Mg(kL%EI-fapzL#uN3mdMJ}6~V<hKQqn8b{w8`is}<4Ng?(o`sSg%uPnhDZyMla#vVC%il(<v!;bmaQCS?evCODW`cZeT5c|3HNy5$+K{c{5qJOmSyuM|X%A_3)k2U|E$+Qhj=gy<)G!$Lb!$5}pLt9ovH}KqaM5)cSZj)kv^1~PPHxxKNfoMHQt-%mq$cK`kChC9HmVj(KRb(NaW9wO#ru*pNamJ!1<`a=1s@Zunw1TDE6SPMOh-Kt$?&gOBzB)#x4e;{LML6I4Vg*$@7kaob&>k!MatRMk#e#CwRza!bmqCu<5og<P<7H((?^dY$^Dv-$A(gRH*Pb9M;BpwzO`k8pQ<B*P21`XAQ|W)*4nlWU$zFc%P~p6OL?q)$#qO0n)?Qk~2TZhL$H<61j=}P&TeP-Rtcd{fo!Th_Y)7{9OQGmAXx6!+5nkwI7Ywio+!lgri|bHHTSdgkGGW`BhJ1!Rw=(;HLO+b=8sZm}tX(W?>H?Dt>;6xuL)T-G_p*=)Bbt2{zO7`z|2>u;%_Mz6(}x}gqZWC>DX1Y03^UnuKD=<r4Pc2WyR;R|zYf^KVuK<7HugO@+J=!kP)H6_@HJdQ3nBE(nTh+Px{?}oCRCR1>lTCL%b-It->1A|?#?e@D~g@{+8R8-Ri2kUiJ4<nAV3S}zv@UzzNae?<0nUCB=l7$QK?T&Tpzl%7H{{2%oI+!^=<OsLPXrP?a_B%(sv=cpK$kHj>t<aVnCNHS37;E3r0<<gS3=-<v2<X)V(liob^$eLu}|p1L}@f>>rq*5!o@m`8vtP@Sl>MbXo$<ug)n_-q~Z%Xb1#*7H_N?f3yhS^ntw7n^$(wQo;>tiho`1HKII0B`U$pBDsk3_~#>SSrn>}Q$Y(1W>QjvqUfeN$Zsy7L=GXT)Kj*s$-}B}2w4!Jsl3myV=j?i{=95?)fi?`%o=OlzS(;+IY$QcMf%GSbNbMihwl$DLT4BxK`ej~yH0@vUD^S#HIOXYfiznn<heqC5TTM9DXWb*P|bZ(!wjt7LJ9tMzjxiK8T_LclIu%+lxzan$#`+qSiO0Rq#FmCTfJ}M!0pA-O(Ods5r8wQ(bHIRUzOJ;+mS!I4P=r{pXDZm0a5nw_`yancs_#Dse?rmO`_rTxrG5}z{T|FH!6ic^<%CNt#QgXf8Ef2eXi|1&#)p^Ei2g%HCHIOmiYP7VDBb(fLL}~<ccM9L)29Vj&D%SFJk%q>rG{9G@G+-=>k&d80*}z>OxUpV6lN>f%BVd*_^$<p&>w!2c&J@{-Kyd#WX{|H92dH;J{Ufn7pXX#h9gKY4mM3$?2fDj$HEH#!HVKkE_u$07mr8JcddjxC{u$&`z^JR&Z%Z-S<}@keDuM;2`sDV%dC!dCvQhdV|w9vRi=VXCP{C>a0=!6r^loJV(+QIk93M0-G8b!e8{*K-f?$PjO&hX(7a=<D&H^9@)mf(>)S8qJ0l;tK15Xs>@B~;H92m`(ljrlzco$=SVgafln)C<tC8WmXbQA>co``Kg-<!LDGr4CCtody+uj!t?d^l<%C_<#iOjB9QjFo>|HZ`h%F|=k846oenm4P+Gu2tB?yAMhZ2uBr)-q|Uf&+c&dPdLeLv~07%`XW(xVm=$oD<F-O{fG7DWwB28QsE5^eM*%*{*c?<^?Q{rHp^0sJHgv2ue&N&X@31=lur_orObNEjb<Rp4mtj{e+FCbz3WjHW`A-7{$t)xBjr1r<uYCu7D`1cuq%)`xMp&uns2^n2f=xuVWyUFKozO<bVH8D5%ii3LnoFCq+RY?)hJqd3}3G1dCeF~HJaAeC+(XG&%bt?0Mc+U+h3R;bS4yNF~Und|nkK#>b*EHr?>-Bdz^Xr#Wjeft^``Xp#lzUY_Z*{7NbCWUmc+Lr}6RJmR>3+pYc>7mGlcTr9777uGFHgsOoj^+j>^hmUGe*^8?lgol?(DEtO*%;ij@F*q^d*51Rvcr89Rc;v?HoIsNb+K5geW8KBCez+f|Ac7Yl|bkb7Ev7QS6RV~01iVu4)YA{Z#gHlLn~K5pRjw2TqR<srPPiXz89Py5&ve3Q`?-3;EE3wKI?r9;yMIDnIT35lsGaz3GTM!i0KtO;H)LPG(x(vBJpGli><`K{;04&oNf4x;EL+nA<k9hg@Euv)Z3J*a4FoSDb&NqCH6*{F51>--&9Z~edCWMCh$Hcz(NjRF!sUmWeml1JZtB#@tE~egqeFP626L+P>4Y4xDGkp8Zxp6@&gKAM`L3z9*&V9g`9+5Yx}ir1GVhwiG}enD1{EE2w0qwTTH`*;&Mox_~rw_&0L_vLi0EAkmSv{%%{!}V0t0*p)*$Y({2A~7*JG|PB6$$Wky;7nG}6P&vqF4V0r{L&G*yHirRSk6;SVzu3PAC9U)c|X4v@L5eAuHc>nt~{Q#b{N8*jJ=;s6CnS1G9aBs@_hYE{@7>)!qlzpXUdEm_Gf|Q5xt~v_PmLJr2)yzTK`z(tsS5xRf%g{It02e~H>*S!))FHxx0k3(7{pATPv)YwYuOUTVO)HA_<ao#HH*2(~r#^wwS<DAL$5>wFlg<t3%lg_jdVZ#p6a7v^)Gpv26$xy$9a3nJ?Zld=2am`z%P8H(OC~d!XFs*O)5*Aktdd7vmAgvwDT!amFT;nr8WT|@oq%kZCwfbtnxOkA(ikAD9+|#Va=s}WRZ4?co2dt*5WEQ!E#|$TGbR_GCn}3&60Guk;H6|X6>a`O<p|hZ@o5UmoF(jBq$Q4W`{ceT_{KYRYeYd(qe!@FCroJg;fN<cHypUGukcZJ2-UCsl!T^x7x7y&aqL{sH%xba96s|w{trlO-@!#!Xq@8W+gr>Rn+KtG%PI%bX~4CO(>@o2!wy$ynAw+)i$9+6jd4zz5^QD2;|DqbYF1sx`M86=#af~8-dScJX$C$jH<bQ7p1PWZ8}t75md+yUP`xdBiqR~AEWhy%Qynx{&LG>&<L%6)CGq_t%Ax_CoAVIJ8!N`r1>L6-@2u(aAjXLT32u0p=<JU~9Nm^3d?XWUh<?f|%_@5t@5C>NS&dmnL1r455RVq5^GEL7)KVahUO22WO^2X=xww~LMCYF-l-z!#0{**T3gt8?Ak+NV&iz3?bcQ2a#x5;r+29jx2q$m2&qr6wcda3(xQcS9a|^htehI@S;0K;-{hIw9fqX5Ws+F$t-?tgUvmTWCowAv93T+>KM0}QZp`97O`*Z3JoO6ei5nuj6;7z{TNY2fj;1bj>JfCZ&{J4E2EBxjvrLw6Vw+3wfxD9be$1ems(!l-ZKZ7(rR;M1%!5S)eQ`EiwUHCyM1C`5r=F|>)-yTu=S2Hg!$#HHJ@xXi7$opRNu{g0>kVl9O?^#20{M-GsAv-Rts+uOZ9BVs&qz>Hjd?V@9wO6G!o+g$ICeI-E!xucXxjhkMi=^GBx2VC(%#`CfpHxeLXDu&*K>_GkZ0o`k_NX1%jWmf^C~0SVvp8uEAIsr-szlryDiK|@bOy`dM{0Eq&dRpYvchA>U9hEEHYi2pI(u-3gqu8~Q;eZq*FzpwsA^ybeI!qsvzAWGCKKkq;N&cWuFoocCha_+B>hAgcV3q6b)^@3gPm3Hv!demt)Ojwd)gK^br_AF%94)&ptB^L#wHj=3Z>c+-TJiG4I>d3e>;Os|D}>dc`0Gg5#rygd#@tF<c^p&`&yH#TYrgsPfMb0;#?I}-!uOvN@pZ6=Tl?ZLk*{<@HOf<(&i6vdX@dZbR3(na*NFk5If3n8bF6D4GUpYEVosIqUV9%D6n)4yg;@cAih@DFQZ;hEJ^D5hL};#eOLeK<*DWLp@L)*7aZ8Ckh3x~<K5#rzj~T}=ECgHr<<-~_f#BKQU6*408mHpjQz>46T<lojrJ5aL8=ksk`-B!&|jyED+=CzmY#*+C_8Ku3>V{1(u`x-?#$Erh6><yS2`VH)kh<4U|ayJmpI~{Si}ca83%A?pBYtCQ*ppC6I!csq%~jfmZFjhJ^|M{ouUWB8Mvhr4F_IExd@twi&&<js!K<AeYaTCiub#{{zUBf{3hx5S?|^KSR^D@K$ri8uLhG5T{E#Z_xv;BlxQGE&5X&Vu^|G9#;@)fi+4(;`is0F?Wpvd_r42GHEnt5q+fr!TSfmcs#%z;Arf#8!xL_{*ufD^rpTnpxRC225nS-P)gw3;w>LZZo_*ExyGRqXf(D|{RIhAC8{hi;g~EC<0cbzL7tOMah+zr4JFo={F7_A5b6VGV(6sQIDVz+9*m74;R-Hz9KIvr}1?1hAP^g^=<a$dxTx9Rt#IEZmAq=;)4!hSO8VTqe+Am?#cGq_mTHsi3BQdj3jj_Pbo6VUQPqJEPy*G6(368ranWtFXDsHsEGZQ;ui2Vr=vy$XSbD8clXC{Y{g!vZWBjxg0c%CU3zb1v`_x9cQe6vLIynaP$Og|40^{dlz9B(ne>B;~PhHGy{@xeHYmiob@Pdo(b3H}NtZlI(tM)F!Ud;R6mFkQFj->+E_(TF7=Ej}kl)z-E32*BU~OKM{vU|7J&00FdU$I%G@!;4>CvBYQl0ssI200dcD')))
    partial=json.loads(lzma.decompress(base64.b85decode('{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;2IeO30(j!;KXb*GP3k@=WRT9=KO!m9W$0dDlH6YF=^L!d7}aFeG`VBwSfWiFymfcujpBj!F3fwxvuhXVn~9Pjnw7zpf}uvpP<KDi$@Vq0bY7gZCTit$-Vnn=pqLefA|*(Zh2kTz_F;Nq{QQ#<TIG*=dCl3dXnJo$iHvkCbp~|DoU#zU6rY11VO3~@;RHxsIgorx4I4u<5upZNB=H;II@2F{1*B(1lC%i)52xc%Y}v)(&}+B5)!xRqFR?FQbVArOV2`o#BrS5z*L?~qjupLUc*70n#Mq0XcbUJ(`xKO>*4GGy08yNKW^w{Plpy#9+j}i`+T((zQ^gnqzau>^CRiXN0qrpu}DHkbv9+G3})*tPEWki@Y(cf=M={xyL@KErTuaDm|FKP__kxmMQ2s>x@gl;n3<d`c2yg(9k!7nTK@kbwxp>Ubs6(0_2iMB2c*ja47(4rN~fE>GcYgpkg36&)VXHcSmAv`gD(EF`MTEOyhQt1`}$>vfWrVQd^l}UJlTup^lDCTIq(hLGOO}6#QSHMtiLS22t`>fG3f<lH$B^q0(xu-IFmng{D4kbJ~%+yCG{BO-VYl%8ac$pQM733EK;f}GsySfA?-nw6GpDjR+9|S7MIRo#Oi0Pxrxe@Aof05%Mb_Qg`XC}`~XY<x0AHkvz0m07h1+QjbDFPg^RY^VnlARS=Jc$l6{FO6sKgK0=9A#dJynAc+AmzQhX$Zzyhptc4Sf5SH+|DC8J=XwY=!*mBMVI7G6T)s>KCTl<C9GN@_;}A(%VmVT(-*7xrK?G4lDgf9E?A>BrC-rEhUD3=V9UFJC3W80rp+gh#Z;I3~G~Oc>r>U}yRPJ3^zk%uF=`w`XCZRwn@M>u`D{tY=w2xr(B}rNp?+vyi{f5i}5NVip^-3@E9sPy;|>*r4Fous~H6S9-Py2oI7?22&P(tzoiY@LuBfDh4n#o-u!-?`cP%xLgPEHi=X=quydoJY)@6FBr$6)WnN5j#n59o6ep85p0IpVd#0m303d7sh`Bupe@$(-w1DaH7UGG_;hlDwh}yze7ZsleJfLcoS*8<L^F2}*8c?b=Wr-xuyMc2h_5#tS^2t)W~b_tvwT%A2CXMwKMa7Zp=-jLhlMYbP7hMdo;iZ0DGpn5tV~a)G3Kfn*#RZ{`Fdryo$=;7PU%yJh<Oo`Y@drAw^W-|YhHf9&tH(*$XT+>UqeEjLDiK>>ePv(KlzN?YyLY-m#-&c{D|S*_Io-zoSKnn9`jZ}2K8<A1a8+95E;*WV}v~>CfHbB#Jy1QssK2$QZF*~9`S%er`-@kHFZ|CaDi#9pdAPR00000L`va{cr3cy00E^4nlu0a%~NYjvBYQl0ssI200dcD')))
    caps=json.loads(lzma.decompress(base64.b85decode('{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;9i;r)m;EB;KXV)Q|jyOb8eUgY{(YNnq*5aGO^-A%zNxXo*ji^*TecAB)L(Tq~Km^6(rSm5l*BEL1GC@>QODT>0)ImgdAgVBcp2TLKuJnQ)};>PSo7c3ltX|7S9V?^r9~+6qcdsC>2*6p{;>l?~`dv_MN#Z<OZ3N6I(;n!M^V``txl-pa-pV$t5!dWHGEU?`dsgco=}<?7jauxCO{q_O}c;6dd$fX=zE1<V<KOlUb1jLdOQuIo?WApfcaXet{)?FCpi_HE<==6c#^DTQHcV?{aH#YNr+PXW0BJ0{s~z2eXsi&AWEVXrACTn$~Y3Haz$_2)v@trUaI2?WfoZYxw{w@*1$Zk+hVZq~IoHL9OcYJ2yJjCilJAWK*WvH^m$ND}wfNm~BE8yk+>NIC!$_A-Po$<d0EDtHw^Ayd?(e!z>CF?Ia6Wm-5!18a4s^O4`W#Rp6N8x&@kChA*_O1DQRb^}L`)-oQ3=*e&)MVANn)mc%oG6;gwO-Z{{<g1$O{WB1#t@?(Xj)xa6TY#tPwLop1KB2l}hm^^;*`p^w17XTtmv=sd^0>={V!&Oy2#60|32QeA5vvO?;y?e2+6U7Q=`fuH;aABTUQAv~48U9#;OF`}gf|`r9=aa4i!^YRao8hd}x;V68VoF^Xzo%tlXb;tT_}?^B>=?DYvry85&11XmZ$Q4q{~eY;-o>-K68S%442}!KB(l%vL@#tca9HfMq++#y-=(zj`=vG_!#%ZO`w#BhBBuISicb<)DBdP>^lr-eKL`iCDOh;Cz2A;mm=D_Q#w$>SPR&gx6Ulv7tGRFbq_ndq(3t(UssJ@fH^qJTa1hvz`m}|H?sl$CTB3@uWQL(lG&tnn(_y70=|b7X^!sZS{Zpf!TS9&g?o@AmLCeglm@iCnjtGpn?xeL<ZHgU1s{z0VNuv_)K@@VDfl>b?XeY!mgoszq0Rbp5PR1Vm+HM)z2JYJT(caSIF{*N_y!oNi)kn{5idpg*#^D0jGP<ewxW~6e6Z49E+u~FeewfW3#uT$`Tzl-OEgd<G&0MZ81E;H#F?_8>yu0KH9&5>>33Ua#=}c1W^7vk4k5C*Kz9VveY)atN;Dw^tbp8Z%al~n~?uY8>=*yh2V#uv9He(-5{0^0}fe7FuqQZ}5S`i3oP5z6-myoxFvwxu5@jK=A>lHsGHO+9!paq|O(UtRQRFy4%R~GL|A?iBtC7<d)JcLrw#kJGXv*}4?@Pa`{up6Szq&MAk=8ls}1?pgGrptV1NhiXttU+7qEH<u4%6fRK{S6spEnyMUsWA|-iEv{=Bck8P0=B^m%aC)SFqMU78Cx5Dm`Izw8wAaVZUhFTKe}Mle=-oBLf8u^bx!qX35U01Z%{Om>|#XJ4d<OJTmIEIA=&T<)|e>vH~LAZ-8)Wv3!Cc394>9sL>@OzNTjifI*4qt#~BCNXvp)QmNZH5J|f}BVi+HwH<ETK6OCaIj-_{FzY0OD`IjgMO#k%6o<r<nkzU3cwkhTBMreJ5GOoN03*c{k{p=k&u)4*B)at*rmj|p!JwQ~G;68pnYEm4xQeNw9&UYSf45QT($hSK%11_s>W(GemmiB!fi86sXF_LxAf}gRhP@3X5Pfj1ff(5CJEqJ`$MtA0DgY4oVSjsH*KxtiQv!a|>T*(0-kY+Wle({|SrwPt{U@T{%Xs@-%n=I^>pHT|kn^Uh)f5#ktZ!L!W$g4cgBn4P?3iJAX!dYQ6i)4^ICjLfNc^%lyf-?4u9%D(&@D+aVQ~!Rvb;weEz%Jlzs9&x*Osz>Mw~MS#&W>|0wNFU|;XR<ghP#oCOH0GJLqA$TY>9Pz1TkU^Gu=6zatpbEumZqzYI~tNxVBYn;5aD_aYAmept!vvOmROoH=7ov@4{6pD#GS2RfwBb{nz+iklD7;krVR^6f!J4J{)ECXHKjt!VQ<0+p>V-aUNMvHCs%z!Run%h>fJm+{a#kKQ2dA>3pf-KRW!=)hBm1+=f7IFD@=cFE;2lf)u_}kr_I!W_a+vjGJf;=>#GZXVv>st2x(x^4&47+8c+shpAClHUjN2(o}6#RqpDFdPy#hnE~@d(yXzLaXM)x(><^<Vd!l8%A8Bn$LE^;A<^?xl&O+Po$;)($c|(?YbS(~w~y)TjM2rZ^Kdu9(u^Nelb)<i1ZF;Q_wN0b)LwdH729idQ&9Z%b)XSdasmVkDHCGJONP~s0(o9i-5n8ZiG3*$fvD2I`wib(cA)lv00000NIZx8!-T=h00Hq0o4o-5ci`7svBYQl0ssI200dcD')))
    alternatives=json.loads(lzma.decompress(base64.b85decode('{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;9GSPnOy)qh=L;BUy*%VbRx1Dc7xSvR9l6O1aK|_5VJS37|!(C#AV+U+po>$fMcQyo)tm(GDB*tfxr-!iG$Cai8Z(e_m!3X6wywa==32?Y2Tf={Qh&xAEf<MqGOJmb%GjReBNWCrn)v`k>aLBtOGr{T76zvqXhTgT6e~MTa=hpjAken?G02|-wK=4sY%J{lWYm-Cj6%%=Ue$04dR2kd$ao!6fYX!cN|^>=_x|`4fy`O-_0xe=^)b^UnK{IW*&ksb!n?ud0tDcP;kU__AMB>ow`8E>y9Gt9siaQ4lBwaEJUEK%K{OZG>Zj7i07R{+5v;3hA>)!->2JH?YFm4J@}3bJ()GF0}kcsI%3TO?{oFFoCN$h2L9ziXU@Kmw(yenVr>@I^GGKeTO=xjG?l0>3AMo)Ws#k|-MDdX#E?}X5(W1&U(-4M4Omx0xSa+BM|yV3d`CE<Y*yCze@d9f-z8w<7KPZf$=($@Nk>*#DylX}o)A9j@2!D&81JK<tI9yumg)f5*bkITNy$Q^dX{*QvVLUOw<82YSp568LP?iRDoqf}A8`TzDB~`n9)}0ffQbp?dBqy8zp$YY)_&|p2=ZIW<|!Pq^Hj0v*-gzoF76%O?(F1~RMv{Pgg8>i4@j5K7MV#9-I>)5Q=7MwsXbKa$G6M=Mr6#5;IP?VXtDvDRY(&d{5+MIwQ+vRw5UBA?dJuFFbg$S4bv_|7PH70_?$mJDmvdL#_eNU90>6o%6b0O2w@nfPg$#TOw9bVI!`_MGqnq`{hN{qrBCLj5@rd}%^KD#gsk;~mGAP2l0ZJu6s>AxzP0DO(z}9!jkD#qX>@gD*$;$B!d56vcWd4ru9bkSY9|i8lXle)oV5b(-pT8?U;ZUUT!Q`M3P~uFOd!t>8|m3GWC<=A0_8o-91y^m))<tT#%QlUz{Dg(+KA)GC~O{ln6sWdk05`)c7x7Rd)qJ1E$kOjJlvI+lB^|xN6@zqx!=HwUu5&XR3I#nlx}93j_9aag~1=UM0!FG=?W9G-DuiNwNMLzcGn0(P4jn3P*X()(%U`R50o-v3+BJ<j?G@j`u)2d@<@%KjH64_zDZm|sEpQ;A%$X)@9$Htb$Mmq)V<CXeeiYDPoZanE~=xMgFutPCEkmk3b<i>4mX1u#GHoyt?oU@3&1Gt#s=#bNGX}DUl|P!1Sg|<+-lG-QBNFd%}_P{GvqQpFmmyb#5C0c7<FV|Qp4Mn8!?3vFk$m`Yk-h}oB<0@w0$p~n{gfrcye<x{Z%cD9op^DEHYU1-J5N;QT1&be<3~}Am$<y?sUF%HV|4O?yQOszH9R6G-V@(Ed^$qU<rk%c{Y?CGyFW08Xx+G1QN2->HS%MF5yzYh3${|i*;@(!#9bCMr_lU@J!l6e|z1le6eF4TEk<a)tb+w2rogyT%6q~Yj%$a;}sVSW>2Wo)l}cjhE|E$V!Gai#_nKR!Uu#^;6Qi&V^8#_k9gxF09?5l1SoI))By}27lD!3b#I6QZnXT5u@3-8pgc!JHSra)|3xB`THa6e648Ah@D4!?pOijjG$v+3E_6}%p-AFrpCP@!XS6!Ycn^J)e?UlnZdSRM4=}OtV~G|ma;s^tcs&-s_PE1QBmHnT>u4gnDQK&FxQS{qElSO)_=T)4UgAwMHOi%QXC(3kHED#Napz+XKTPr&v@tF?eLPoT9g);%WXb`AHIDg?qWt{u$*$<;S7Q9`B_ENN|IenhK~lz725NJbXO=&_EA#pk;k!dmWSshj7U-|P9Bi8@k0voh%Aq2VgO+SG<=5t38429Vm!iWlZ)fviyDyWfql$XDR1J7kq_XQBj>!<LieaG7o!#&XI@lI~-ouKl6o@CGmlKe8ZvK8rT(nR;4wE3+Y*;LEVmHu|O?wsA2BHlJi6(H2i%_de)qfGkUqWQTBkh$qdIy5CwJVBYe1(LwSON$s#(t}G^=yf+hKVDFCzktP=8R7SwwHuc)bz@i11p;RE3mnCKQO8i$W0zS4`FE)w$OIZpwWOBtH<WdJF-jWj6QjJoGe(sqP-<b6(n4YhDyA`Y7~3S4po?d<{*WQb=9Lca+-r+d}*|B>qR0v3<p=>W}G@Y4=fRw`H+2+KvoDOHc2X^$Q3&|T@dV!sOewC<HM(6EvYKk2;5m4y1rdzPI!HH*oGWfZc)RNRu{?^!9^C-h>z;=$&9Wm-c`QcY<vg#W^B7h4+BUATK8ZlXVp@D6pdQxNjMDb&SK}62e9K?vv0)s9H_Ty#6+Pl&RM}%JgRHAbtOV}L{<g@l`J!3IEpK`B$|ZHD=7sW;YIyJTUx(XMJT9x#?#GIuf0ox;Bm0vgp=Y6oelRU!rba#n9Il?pefLP9Ks~tM#+7~A>uV_TLeBH{!PfU5RTW3hfDIWpICSMxWJnr$Yx><o7_sR@)#4dgdq4wO$|aEWJERaSIs&}BXBYH!dw^NP+<47NJ&U}dD_IE9D~EGXG0G)Rs5I1J6Z_%!Oi6C?!irn-S4o02M~}n<QJ-yRrc67N(=IfQc`C<PoV)%;9mWOlK%_|?k7+7`~sb^<>MlV>C4_7`2xor8xOyG_`svBm9LdA0#yaZ0E8`uh7ltYd<VVS8JQbDWXmp4na)p9sM(?%J>Fy)Be{-g4J!h@!Y4tJ&0$?F82cWNXQb_Rf|e^-@O&%8e=>S2vcWknS3t4?$114Qr*~A7kSr#?>*}kug#b<kE|Wqz>F%EVc|U1?a8d$0H_`6vs*&*3k?mYL(n%AbY)|}5n2fW1&^kjqUYYxmeOIDh)mE$`;fg*)xXP{(n!#p1B*j+o9-VY<WDdsm0>2gzQj1-g1`TT`xW=Y%5L()G*Olcq-*rd~+0)%P8s|VaqW7KtTvcY}SLmxem1!sP0f^kv`rx+Zgmp^^D0GwUz_Q}CJeG_kjBk;6W)SwdQ(+k_>@wm9BJEPjF2kaL96IH~`}+9aEQG1J6;A589G_6Iy)$U7Ke5XX^C^nCd+4kZ+`S41t&dc|XA8go{WoAgmJGZcN^KR7((S@SqKfy8H(#00&Qm0w&poZNBokXU@X2<;VS(7ayb{x?WcmQ}Kys|giVw&6GO*caCaYoONsf9xdXW9~3SmW~Y5mhg3`LiT1Z{jl=R&W5$Z3>=)K_jV1khhsb>AKaYc39GJjSiO`XlzV?b>YoFf0S)rz{5cqdj`crLp4#dY$!7<$S}tNQQAFrB}MWSeM$C^V6L(_iv?&RnSwC#KkKKQhs}QesX>7e%|x6Spx%p&~CXIu1%9^4D+vOqB=P6?8Ej}iQPp}?~-H@jU|D_HVoeO+FOUFn`Gy~1YGEOGyPUhN12YR=>gx0s(_(LJ9|E{bT(9V?<HH7L6Vm1mEfj@I4>8FvRwPI@fdokG+W{Xga=!%xbwDRq-$@~P0>89x_UX6>`298XWM@6K#Dsac%gm-r{e6x4fp+yRN+Y1fn~zDs<1o9-QFO;8x74xI-gGD!{_Z+T7_gwsfGSfG`_qVZ$a_Juqu)Zq`MDh-MUw{;Hnbfb~z5M8z)^$nF7wlbi49hDQUz{7*;b$WVB5{jNjW|Gyu?gKNteoP*u-YXu)`9;RHN%W7$P&ja3|?DZeZxo<$i+sxNR3vmdfc>7R0U&(foB^P}KwI{B2)BZ6t7g{q*dnh2EnKj&6UGijeYF0@&lIJ7DGb>g!!A}sKHcXSmu*m7LY_KtVE=EtzZeh4N`s67*&@tdn7Jj^&%V~()X@2rra-k6P7vR??CLt_4eTr@dU^lifgo+@Sbd2RT;x;#)u*z8|zFjn$E)TpLVhqDLChp*RcYfSw=<0z!rn@=Nb@&NV$Cp9a3+#BT4NR})QFrP%h?Mb>~LGJC&f5Lf!7(<n0uJx8$2WmHks3$EfiZgVw>|o*;&vM;JXHq=J9y4oEmp#cWwcK7alO?Hcez&tUs%L8=ULhm1ENoOKDbFLF2-WE(Rv^P{m{;GT0Y}~X0J#JwVAy4af)*T*sI`Fe1EywJq%)g$<<@dRc(!Oo`Ofu~;()b-PfOtvi#SeX0BTvl99+M%mIiN(W4}r@bt9?3JAy8s%|XWpcF<-}NE}-kyil{n_S<8%hE3*QuFgBQ7e9ej^$~0}R27RA7#=!GgMv_mh-mX~;n1@Flh87Q|4ga%FORO%@0fv9su`m&RIOfxli%QmP}m*Rf#ggV-9bp>b~1es%P`*CZkX0E@%L8hDr|E~1~Oj&|9oOsqK`HSSR*$yyF{S$palS<5>}_soD<7Z=&x(ptUNtF<%_%8T77}iN5F*4_jux3TcL9|zbEDS97NvboGutm$eS_hj@QJ47G{$Y+a>u*dz?K2YtdvM9m=@R`vVgx#MVcXK<e4dK^42HgS5CD747?!;hh_HG7u|zMklcA_r;JJ-WO}|bTXLPg2Vy#&}0niM0i9tb1!_ZL?Ox>EU8f~Am=D0fa|Fo5`$QUbvcx$;HnVQwMVFF8J?XL*vSxKrolIf4Ea=0i|A|a9WYIjb4rMh$KEp0%5HTPrZ}6>_}7<^Z1XO~+L32r^$k3QSz#f4IYEza&7e}i<?ruAVSd<(0{Si`V7U(Gw+jJ|CIvXk3$hMeAtwj#ReMvLG<i~;emQ&4Ex5$)sr{_9a9UO{S8=qlqHaCYvJ+tbC91ujU?On0^!qk?B%vQUUb)`$)zyMNMUwrozObY%qq}jl2H5ocf!cAl0=G{pC2*&0H;4dlXJXRhrP49PkcJxHCkM4KG7n7!OIe8<EdYdQA^w%eiBpJ9qhvP6%P=#4d3w`<+T~H|j=BrFlr|=#^?<Cgdz2;(-+TuFj|(pI*Xh&tZ66%zb*dw^$8W7EyFkpukNPF`sh@+e$5o%K_l;aH;aJQ5krsj!mLJwFHf2%abzIBTgezgo#TSxAOEvw70thVeTBl6;H(tgt!ra^IB^gsNdUdFt&#4KQIxl<c=7h$^^EW<_@n0ljxKYH13URai4VI53@fcSi%US@YkhLB`S$bKkNmxJXE>$7?Un@vFijb|WSUv{w!KxG^a53-`b@pHG@1j=zy(3$RDlj)p$0Y2UVwpKwcWh0Ypu7=%#|9&{h@&ela+g#RA10v#%49FCGvkVSBj>`Eq^yva0JQqw*A1lZ7hvXLE-~EJEX@n43!Y6u^w(hrc{saQWg}=5apG|DI0hW&8P4>*u~h7cDAA?s`BgwR1$sH2>71)j<E4(I;}gAzO0{c>AoXDRX%NXkI3G+_4rHVEkAQE7LdhtI`&KRJQ`eId+=9c0hJIW<#lEbc+C?j&R9uW$SpM^5FXWiq*z-<Z@1RwH_&-VlZawk3u^~XfPDo0OPLvoZ{ld|g2<XdhV-@~DQNk^q?Qg-$Vp;qwCY>gn(Ym1<JyZ{~nDVj&-@6+Gp<@YTh&s^}k13C=NsokIQ4Y!i*-(K0r|he>g}GyMyDos@F~8anU<prZ@>ZDP9*#WU0nUzk!rDVDCzP>gvD5!jUCzezJ!X!K&3$eV9}4@gxw=yX{RQyB;KWEJl55p1$}v!QpZUZ(?hgDn!dh&njC=s>th~htd`XZJ-*VIu{*Cd5fl2zA_2m1~Z|AzG2M7r;`g=^dF5Dre(LUWt)$K+vUuI&E<{_OxbB%XHq{gqpc+vDO?9&CNpq(~&M^>MczY+^lv*TV&phRB_vi_p$qF>>?bt!*Z7v+=dCm#`()5?4Z1OURcHJ8bWKKp*y2i%h6<l{EmE_A%Shpek--9e`6W;2twzXR;YQ&mLd!Bka2+?8nKHL4I!4to$NG9UTo#@lb!sZ&ibS8}9ZW!++cCz?Fg+E=&8c(cU)qx^5hHRMO)w%ddHG_>fYLp>f*YAdLLSQIM0TVgTp^8URx7utINnzs;a%hK(7zenA2theFp#=9E0khrfpvjp3l$Yes!tX7EUU{=h!YYi&9cpS_6Tp`?TU82f}RV4-!1BjCgK#gyU!&NvRQN(Ofys^;;5{qHD6P6(Q0o^Hb&%9pNYs`vdANPj%vDWF1ZsTp;DeXIIK?I;_zBrcg^IY}^Q<KW96Ke@wiOWDFI(cZsGrKXC>2&*;=xv}%3rL}!{ktE*o__j!ppYmVB$<^0kv?&gAibkBOAhZ%k8>tSO-wb3K}XZzZo2Ri(^>!k00000vqRxezi9Xg00Ffn_O<~4_YAiCvBYQl0ssI200dcD')))
    labels=[canonical_shape(t)for t in trees]
    _check(len(set(labels)) == 286 and set(labels) == shapes(9))
    _check(all((len(t) == 8 and all((0 <= p < i for (i, p) in enumerate(t, 1))) for t in trees)))
    _check(all((tree_table[t] == trees[t] for t in tree_table)))
    tilt=tilted_projection()
    full={i for i,p in enumerate(trees)if covered(p,tilt)}
    def recover(node,forms):
      if node==["zero"] or node[0]=="seed":
        w=propose(forms,[0]*len(forms)if node==["zero"] else node[1]);_check(w is not None);node[:]=w
    def recover_bary(cert,forms):
      if "seed" in cert:_check(restore(cert, forms, cert['seed']) is not None)
    for d in grams:
      p=d["parents"];trim(d,True)
      _check(d['mode'] in ('plain', 'min', 'mixed', 'root_min'))
      if d["proof"]!="cosine":verify_tree(p,d["proof"],True,mode=d["mode"],leaf_hook=recover,shortcuts=True,bary_hook=recover_bary)
      full.add(labels.index(canonical_shape(p)))
    full.update(check_cap_seeds(caps,trees))
    roots={i:set() for i in range(len(trees))}
    for i,t in enumerate(trees):
      depth=[0]
      for p in t:depth.append(1+depth[p])
      roots[i].update(j for j,d in enumerate(depth)if d<=3)
    for i,j,node in partial:
      fs=[symmetric_form(BASIS[0],tuple(-x-3*y for x,y in zip(BASIS[0],BASIS[j])))]
      fs+=[symmetric_form(BASIS[0],tuple(x-y for x,y in zip(BASIS[k],BASIS[j])))for k in range(9)if k!=j]
      verify_tree(trees[i],node,True,extra_forms=fs,mode="mixed",leaf_hook=recover,bary_hook=recover_bary)
      roots[i].add(j)
    _check(trees[254] == [0, 0, 1, 2, 3, 5, 6, 7])
    check_254_alternatives(alternatives)
    return trees,full,roots
  def _complete():
    trees,full,roots=cheap_checks();seen_254=set()
    data=_original_records();pos=0
    for family,t,key,j,opt,length in records:
      mod={};opt=dict(opt,tree=t)
      for n,f in factories[family]:mod[n]=f(mod,tree_table,opt)
      raw=data[pos:pos+length];pos+=length;_check(read(raw)[0] == j)
      process(mod,raw,1400)
      _check(set(opt) <= {'tree', 'pair', 'both', 'cut4', 'signedblocks', 'capped', 'idcuts', 'ranges', 'box'})
      if opt.get("capped"):
        _check(t == 254 and j == 7 and (opt['capped'] == [[0, [2, 5, 0, 0, 0, 0, 0, 0, 0], list(map(int, key.split(',')))]]))
        seen_254.add(key)
      else:roots[t].add(j)
      print("checked",family,t,key,flush=True)
    _check(pos == len(data))

    _check(seen_254 == {'4,8,7', '7,8,4', '7,8,6'})
    roots[254].add(7)
    for t,base in roots.items():
      reached={signature(trees[t],j)for j in base}
      if all(signature(trees[t],k) in reached for k in range(9)):full.add(t)
    missing=sorted(set(range(286))-full)
    print("Missing trees",missing)
    _check(not missing)
    return 10


  return _complete()

certified_lower_bound = verify_monostable_lower_bound

def gm_volume(vertices,faces):
    # Signed tetrahedral accumulation, with exact directed rounding per term.
    scale=1<<144
    floored=0
    count=0
    for cycle in faces:
        a=vertices[cycle[0]]
        for j,k in zip(cycle[1:],cycle[2:]):
            b,c=vertices[j],vertices[k]
            floored+=det(a,b,c)*scale//(a[3]*b[3]*c[3])
            count+=1
    need(floored>0,"positive volume required")
    return Q(floored,6*scale),Q(floored+count,6*scale)

def run_evidence():
    summary = {}
    for name, points, facets in [
        ("submitted_112", SUBMITTED_VERTICES, SUBMITTED_FACES),
        ("mmwth_113", MMWTH_VERTICES, MMWTH_FACES),
    ]:
        need(
            all(len(p) == 4 and all(type(i) is int for i in p) and p[3] > 0 for p in points),
            "invalid rational vertex",
        )
        proof = verify(points, facets, centroid_mode="exact", all_supports=True)
        need(proof["mono_monostatic"], "equilibrium count mismatch")
        margins = measure(points, facets)
        vl, vh = gm_volume(points, facets)
        summary[name] = (margins, vl, vh)
        print(
            json.dumps(
                {
                    "body": name,
                    "faces": len(facets),
                    "edges": proof["edges"],
                    "vertices": len(points),
                    "stable": proof["stable"],
                    "saddles": proof["saddles"],
                    "unstable": proof["unstable"],
                    "radius_interval": [
                        margins["first_contract_degeneracy"][k] for k in ("lo", "hi")
                    ],
                }
            ),
            flush=True,
        )

    need(len(SUBMITTED_FACES) == 112, "expected 112-face submitted polyhedron")

    # Compare exact mass-centre displacement tolerance after rescaling to equal volume.
    ours, _, vhi = summary["submitted_112"]
    n = Q(ours["first_contract_degeneracy"]["lo"])

    mm, vlo_mm, _ = summary["mmwth_113"]
    o_mm = Q(mm["first_contract_degeneracy"]["hi"])
    need(n**3 * vlo_mm > 6**3 * o_mm**3 * vhi, "6x mmwth factor failed")

    print(
        "Verified 112-face homogeneous mono-monostatic polyhedron with >6x tolerance "
        "vs @mmwth (113) at equal volume.",
        flush=True,
    )

    lower = certified_lower_bound()
    need(lower == 10, "expected exact lower bound 10")
    print(json.dumps({"interval": [str(lower), str(len(SUBMITTED_FACES))]}), flush=True)


if __name__ == "__main__":
    run_evidence()
