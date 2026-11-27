"""Build proof blocks for all sorted five-digit profiles of size fourteen."""
from pathlib import Path
from make_maxfive import metrics,child,qstr,full,pre

def make(tag,profile):
    front=[];joins=[]
    def visit(s,p,d):
        cost,hits=metrics(p,d);stmt=f'Classified row5 reg14.entries {hex(s)} {hex(p)} {qstr(d)}'
        if cost<=1150:
            nm=f'T{tag}L{len(front)}'
            body='scanRegistry_sound row5 pick5 reg14 250 _ _ _ (by decide)' if hits else f'fun C hp hin hm => (scan_sound row5 pick5 250 {hex(p)} {qstr(d)} (by decide) C hp hin hm).elim'
            front.append(f'theorem {nm} : {stmt} := {body}\n');return nm
        if not d[0][1]:
            a=visit(s,p,d[1:]);body=f'classified_drop {a}'
        else:
            v,l,r=child(p,d);a=visit(s,*l);b=visit(s|(1<<v),*r);body=f'classified_split (v := {v}) {a} {b}'
        nm=f'T{tag}J{len(joins)}';joins.append(f'theorem {nm} : {stmt} := {body}\n');return nm
    d=tuple(enumerate(profile));top=visit(0,full,d);mods=[]
    for j in range(0,len(front),12):
        mod=f'Tab{tag}P{j//12:04}';mods.append(mod);Path(mod+'.lean').write_text('import FourteenRegistry\n'+pre+'\n'.join(front[j:j+12])+'end TernaryEdit35\n')
    prev=None
    for j in range(0,len(joins),700):
        mod=f'Tab{tag}J{j//700:03}'
        hd='import '+prev+'\n' if prev else ''.join('import '+m+'\n' for m in mods)
        Path(mod+'.lean').write_text(hd+pre+'\n'.join(joins[j:j+700])+'end TernaryEdit35\n');prev=mod
    Path('Tab'+tag+'.lean').write_text('import '+prev+'\n'+pre+f'theorem classified{tag} : Classified row5 reg14.entries 0 (fullMask 5) {qstr(d)} := {top}\nend TernaryEdit35\n')
    print(tag,metrics(full,d),len(front),len(joins),flush=True)
if __name__=='__main__':
    for code in ['743','662','653','644','554']:make(code,[int(i) for i in code])
