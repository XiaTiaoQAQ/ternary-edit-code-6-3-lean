"""Pack the 821520 length-five size-13 masks into 128 by 128 bit tiles."""
from pathlib import Path
from array import array
from collections import defaultdict
from argparse import ArgumentParser
from make_tables import split_tree
from make_packed_db import pre

def table(items, index):
    return split_tree(items,lambda k,l,r:f'if {index}<{k} then {l} else {r}')

def pack_bytes(xs,width):
    return int.from_bytes(b''.join(x.to_bytes(width,'little') for x in xs),'little')

def raw_masks(raw):
    assert len(raw)==821520*13
    xs=sorted(sum(1<<v for v in raw[i:i+13]) for i in range(0,len(raw),13))
    assert len(set(xs))==len(xs)
    return xs

def records(xs):
    block_size=64
    sub=128
    groups=[]
    for off in range(0,len(xs),block_size*sub):
        start=off//sub;name=f'ThirteenTile{start:04}'
        low=[];high=[];s='import Registry\n'+pre; mask=(1<<128)-1
        for j in range(off,min(len(xs),off+block_size*sub),sub):
            k=j//sub;vals=xs[j:j+sub];l=pack_bytes((v&mask for v in vals),16);h=pack_bytes((v>>128 for v in vals),16)
            s+=f'private def lo{k} : Nat := {hex(l)}\nprivate def hi{k} : Nat := {hex(h)}\n'
            low.append((k,f'lo{k}'));high.append((k,f'hi{k}'))
        for tag,items in [('Lo',low),('Hi',high)]:
            s+=f'def tile{tag}{start} (b : Nat) : Nat := '+table(items,'b')+'\n'
        Path(name+'.lean').write_text(s+'end TernaryEdit35\n');groups.append((start,name))
    s=''.join('import '+m+'\n' for _,m in groups)+pre
    for tag in ['Lo','Hi']:
        s+=f'def thirteen{tag} (b : Nat) : Nat := '+table([(v,f'tile{tag}{v} b') for v,_ in groups],'b')+'\n'
    s+='def record13 (i : Nat) := packedRow (thirteenLo (i/128)) 128 (i%128) ||| ((packedRow (thirteenHi (i/128)) 128 (i%128)) <<< 128)\nend TernaryEdit35\n'
    Path('ThirteenRecords.lean').write_text(s)
    print(len(groups),'record sections',flush=True)

def table_parts(tag,values,width):
    block=512; group=64;parts=[]
    for j in range(0,len(values),group*block):
        name=f'Rank{tag}Part{j//(group*block):03}';s='import Registry\n'+pre;ops=[]
        for i in range(j,min(j+group*block,len(values)),block):
            value=pack_bytes(values[i:i+block],width);s+=f'private def chunk{i}: Nat := {hex(value)}\n';ops.append((i,f'packedRow chunk{i} {width*8} (i-{i})'))
        s+=f'def rank{tag}At{j} (i : Nat) : Nat := '+table(ops,'i')+'\nend TernaryEdit35\n';Path(name+'.lean').write_text(s);parts.append((j,name))
    return parts

def indices(xs):
    # The position is a hint. The kernel compares the looked-up cell with the original mask.
    nh=655357;slots=1<<21
    for prime in (2147483647,4294967291,524287,982451653,32452843):
        groups=defaultdict(list)
        for i,x in enumerate(xs):groups[x%nh].append((x//nh%prime%slots,i))
        if all(len(z)==len({h for h,i in z}) for z in groups.values()):break
    else:raise ValueError('secondary table needs another multiplier')
    offset=array('I',[0])*nh;keys=array('i',[-1])*slots
    for pos,z in sorted(groups.items(),key=lambda kv:-len(kv[1])):
        for k in range(slots):
            if all(keys[(h+k)%slots]<0 for h,i in z):break
        else:raise ValueError('displacement')
        offset[pos]=k
        for h,i in z:keys[(h+k)%slots]=i
    for i,v in enumerate(keys):
        if v<0:keys[i]=0
    assert all(keys[(x//nh%prime+offset[x%nh])%slots]==i for i,x in enumerate(xs))
    d1=table_parts('Shift',offset,2 if max(offset)<65536 else 3);d2=table_parts('Slot',keys,3)
    s='import Graph5\nimport ThirteenRecords\n'+''.join('import '+m+'\n' for d in (d1,d2) for _,m in d)+pre
    for tag,items in [('Shift',d1),('Slot',d2)]:
        s+=f'private def rank{tag} (i : Nat) : Nat := '+table([(k,f'rank{tag}At{k} i') for k,_ in items],'i')+'\n'
    s+=f'def rank13 (x : Nat) := rankSlot ((x/{nh}%{prime}+rankShift (x%{nh}))%{slots})\ndef reg13 : Registry := ⟨{len(xs)},rank13,record13⟩\nend TernaryEdit35\n'
    Path('ThirteenRegistry.lean').write_text(s);print(nh,slots,prime,max(offset),'hash sections',len(d1)+len(d2),flush=True)
if __name__=='__main__':
    parser=ArgumentParser();parser.add_argument('catalog',type=Path);a=parser.parse_args()
    xs=raw_masks(a.catalog.read_bytes());records(xs);indices(xs)
