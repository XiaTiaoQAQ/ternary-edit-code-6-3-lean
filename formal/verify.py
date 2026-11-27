"""Replay the kernel proofs with a stock Lean 4.14.0 installation."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
from time import monotonic

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--workers', type=int, default=3)
    parser.add_argument('--work-dir', type=Path)
    parser.add_argument('--emit-sources', action='store_true',
                        help='generate proof sources in the specified working directory without compiling')
    parser.add_argument('--scope', choices=['core','fifteen','all'], default='all',
                        help='core checks lengths four and five and the fixed twelve. fifteen adds the size-15 leading class. all checks every archived theorem')
    args = parser.parse_args()
    if args.emit_sources and args.work_dir is None:
        parser.error('--emit-sources requires --work-dir')
    if args.workers < 1:
        parser.error('--workers must be positive')
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error(f'Lean executable not found: {args.lean}')
    version = subprocess.check_output([lean,'--version'],text=True)
    if 'version 4.14.0,' not in version and 'version 4.14.0 ' not in version:
        parser.error(f'expected Lean 4.14.0, found {version.strip()}')
    input_dir = Path(__file__).resolve().parent
    temp = TemporaryDirectory(prefix='ternary-proof-') if args.work_dir is None else None
    work = Path(temp.name if temp else args.work_dir).resolve()
    work.mkdir(parents=True,exist_ok=True)
    if work == input_dir or work == input_dir.parent:
        parser.error('provide a separate directory for generated proof modules')
    for src in [input_dir.parent/'Code35.lean', *input_dir.glob('*.lean'),
                *input_dir.glob('*.json'), *input_dir.glob('*.gz'), *input_dir.glob('*.py')]:
        if src.name != 'verify.py':
            shutil.copyfile(src,work/src.name)
    env = dict(os.environ, LEAN_PATH=str(work))
    def compile_one(src):
        src = Path(src)
        with src.with_suffix('.log').open('w') as log:
            p = subprocess.run([lean,'-s','65536','-o',str(src.with_suffix('.olean')),str(src)],
                               cwd=work,env=env,stdout=log,stderr=log)
        if p.returncode:
            raise RuntimeError(f'{src.name}\n{src.with_suffix(".log").read_text()[-7000:]}')
    def stage(files):
        if args.emit_sources:
            return
        start=monotonic()
        paths=[work/file for file in files]
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(compile_one,paths))
        print(f'{paths[0].stem} ({len(paths)} modules): {monotonic()-start:.1f}s',flush=True)
    def emit(script,*args):
        subprocess.run([sys.executable,str(work/script),*args],cwd=work,check=True)
    for name in ['Code35','UpperModel','PackingGraph','CoverProof','Quota','QuotaSearch']:
        stage([name+'.lean'])
    stage(['EditRows.lean','PrefixCounts.lean','Fixing.lean','Fractional.lean','GroupSearch.lean','PatternSearch.lean'])
    stage(['RowRange.lean','PlaneCover.lean','PatternCatalog.lean'])
    stage(['DualBound.lean','SemanticBound.lean','CellModel.lean','Classify.lean'])
    emit('make_tables.py','5','6')
    stage(['Graph5.lean','Graph6.lean'])
    stage(sorted(p.name for p in work.glob('Graph?Rows*.lean')))
    stage(['Graph5Valid.lean','Graph6Valid.lean'])
    stage(['Case4.lean'])
    emit('make_cases5.py')
    stage(sorted(p.name for p in work.glob('Five*Piece*.lean')))
    stage(['FiveSevenFive.lean','FiveSixSixFour.lean','FiveSixFiveFive.lean'])
    stage(['Case5.lean'])
    emit('dual_leaves.py')
    stage([f'FixedLeaf{i}.lean' for i in range(5)])
    stage(['FixedTwelve.lean','SixReduction.lean'])
    emit('make_seven_cut.py')
    stage(sorted(p.name for p in work.glob('SevenRestPart*.lean')))
    stage(['SevenRest.lean'])
    stage(['BalancedCell.lean'])
    audit=['Code35','Case4','Case5','FixedTwelve','BalancedCell']
    if args.scope in ('fifteen','all'):
        emit('make_maxfive.py','extremal15.json')
        stage(['CatalogueLogic.lean','ExtremalMasks.lean','SeedFacts.lean'])
        stage(['Closed01.lean','Closed12.lean'])
        emit('make_ext_duals.py')
        stage(sorted(p.name for p in work.glob('FixedLeafE*.lean')))
        stage(sorted(p.name for p in work.glob('PinnedSeed??.lean')))
        stage(['AllExtremalSeeds.lean'])
        stage(sorted(p.name for p in work.glob('Max*P*.lean')))
        joins=[sorted(work.glob(f'Max{tag}J*.lean')) for tag in ('744','663','654','555')]
        for i in range(max(map(len,joins))):
            stage([row[i].name for row in joins if i<len(row)])
        stage([f'Max{x}.lean' for x in ('744','663','654','555')])
        stage(['ExtremeFive.lean'])
        stage(['FifteenUpper.lean'])
        audit+=['ExtremeFive','FifteenUpper']
    if args.scope=='all':
        def matching(pattern):
            return sorted(p.name for p in work.glob(pattern))
        stage(['PackedWeights.lean','Registry.lean','GeneralSeeds.lean','SwapEnds.lean'])
        stage(['PackedLimit.lean','PrefixRegistryBound.lean','MatrixLookup.lean','GridRegistry.lean'])
        stage(['WideCover.lean','TraceGrid.lean'])
        stage(['GridBranches.lean'])
        emit('make_packed_db.py')
        stage(['LaneMap.lean'])
        stage(matching('BucketGroup*.lean'))
        stage(['PackedDB.lean'])
        emit('balanced_sixes.py')
        stage(['DoubleSixMasks.lean'])
        stage(matching('DoubleSix*Piece*.lean'))
        stage([f'DoubleSix{s}.lean' for s in ['01','02','12']])
        emit('make_pinned14.py','sixes','two_sixes.jsonl.gz')
        stage(matching('PackSixPair*.lean'))
        stage(['DoubleSixUpper.lean'])
        emit('make_registry14.py')
        stage(['FourteenRegistry.lean'])
        stage(matching('FourteenRename*.lean'))
        stage(['FourteenClosure.lean'])
        emit('make_pinned14.py','fourteen','size14.jsonl.gz')
        stage(matching('PackFourteen*.lean'))
        emit('make_fourteen_glue.py')
        stage(matching('Bound14Range*.lean'))
        stage(['BoundFourteenSeeds.lean'])
        emit('make_scan14.py')
        stage(matching('Tab*P*.lean'))
        tags = ('743','662','653','644','554')
        joins = [matching(f'Tab{tag}J*.lean') for tag in tags]
        for i in range(max(map(len,joins))):
            stage([row[i] for row in joins if i<len(row)])
        stage([f'Tab{tag}.lean' for tag in tags])
        stage(['ClassifiedFourteen.lean'])
        stage(['FourteenUpper.lean'])
        emit('make_tables.py','4')
        stage(['Graph4.lean'])
        emit('mk_transpose.py')
        stage(['TransposeMoves.lean'])
        stage(matching('TransposePart*.lean'))
        stage(['Transpose128.lean'])
        emit('make_family_four.py')
        stage(['FourFamilyBase.lean'])
        stage(matching('FourIndex*.lean'))
        stage(['FourFamilyInc.lean'])
        emit('make_local_family.py')
        stage(matching('CompleteCellPart*.lean') + matching('InsideCell?.lean'))
        stage(['LocalFourGraph.lean','CompleteCellFour.lean'])
        stage(['UniformSemantic.lean'])
        emit('make_denied.py')
        stage(matching('VertexBans??.lean'))
        stage(['VertexBans.lean'])
        emit('make_grid_anchor.py')
        stage(['AnchorHint.lean','AnchorSemanticBase.lean'])
        stage(matching('GridHints*.lean'))
        stage(['GridAllHints.lean'])
        emit('shard_anchor.py')
        stage(matching('AnchorChunk*.lean'))
        for module in matching('AnchorJoins*.lean'):
            stage([module])
        stage(['AnchoredUniform.lean'])
        audit+=['ClassifiedFourteen','FourteenUpper','DoubleSixUpper','AnchoredUniform']
    if args.emit_sources:
        print(f"Generated {len(list(work.glob('*.lean')))} Lean source modules.", flush=True)
        return
    for name in audit:
        for line in (work/(name+'.log')).read_text().splitlines():
            if 'depends on axioms' in line or 'does not depend on any axioms' in line:
                print(line)
    if temp:
        temp.cleanup()

if __name__=='__main__':
    main()
