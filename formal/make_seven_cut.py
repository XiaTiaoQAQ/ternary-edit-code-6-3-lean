from pathlib import Path
from functools import lru_cache
from make_tables import graph
pre='namespace TernaryEdit35\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 100000\n'
G=graph(5);full=(1<<243)-1;head=sum(1<<j for j in range(0,243,3));other=full^head

def goals(q):return '['+', '.join(f'({hex(m)},{k})' for m,k in q)+']'
def hijos(p,q):
 m,k=q[0];a=p&m;b=a&-a;v=b.bit_length()-1
 return v,(p^b,q),(p&~G[v],((m,k-1),)+q[1:])
@lru_cache(80000)
def count(p,q):
 if not q:return 1,1
 m,k=q[0]
 if not k:
  a,b=count(p,q[1:]);return a+1,b
 if not p&m:return 1,0
 _,a,b=hijos(p,q);n,h=count(*a);t,z=count(*b);return 1+n+t,h+z

def main():
 front=[];joins=[]
 def visit(p,q):
  stmt=f'Excluded row5 {hex(p)} {goals(q)}';n,h=count(p,q)
  if h:raise ValueError(('feasible',h))
  if n<1650:
   name=f'sevenR{len(front)}';front.append(f'theorem {name} : {stmt} := scan_sound row5 pick5 250 _ _ (by decide)\n');return name
  if not q[0][1]:body='drop_met '+visit(p,q[1:])
  else:
   v,a,b=hijos(p,q);body=f'quota_split (v := {v}) '+visit(*a)+' '+visit(*b)
  name=f'sevenJ{len(joins)}';joins.append(f'theorem {name} : {stmt} := {body}\n');return name
 q=((head,7),(other,5));root=visit(full,q);mods=[]
 for i in range(0,len(front),8):
  mod=f'SevenRestPart{i//8:03}';mods.append(mod);Path(mod+'.lean').write_text('import Graph5\n'+pre+'\n'.join(front[i:i+8])+'end TernaryEdit35\n')
 s=''.join('import '+m+'\n' for m in mods)+pre+'\n'.join(joins)+f'theorem seven_and_five_others : Excluded row5 (fullMask 5) {goals(q)} := {root}\nend TernaryEdit35\n';Path('SevenRest.lean').write_text(s)
 print(count(full,q),len(front),len(joins))
if __name__=='__main__':main()
