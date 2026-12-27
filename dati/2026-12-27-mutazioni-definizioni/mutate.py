"""Mutation test of Tests/SemanticChecks.lean. Works on copies in the scratch directory only.
For every mutant: one definition file is changed, the definition files are recompiled into a scratch
directory which comes first in LEAN_PATH, and the (unchanged) test file is compiled against them.
One Lean process at a time.
Use: mutate.py [NAME...]; with BASE=DIR the six definition files are taken from DIR instead of W."""
import os, re, shutil, subprocess, sys, time, json
W=os.environ['W']  # the repository
B=os.environ['B']  # an empty directory for the copies
BASE=os.environ.get('BASE',W)
S='Davenport/Sequences/Defs.lean'; P='Davenport/Sequences/PartialProducts.lean'
I='Davenport/Invariants/Defs.lean'; M='Davenport/Metacyclic/Defs.lean'
F='Davenport/Frobenius/Defs.lean'; C='Davenport/Additive/InsertionConfiguration.lean'
FILES=[S,P,I,M,F,C]
DEPS={S:[P,I,F,C],P:[C],I:[],M:[],F:[],C:[]}
MUT=[
('S1',S,'  S ≠ 0 ∧ (1 : G) ∈ prodSet S','  (1 : G) ∈ prodSet S','empty sequence product-one'),
('S2',S,'{g | ∃ l : List G, (l : Multiset G) = S ∧ l.prod = g}','{g | ∃ l : List G, (l : Multiset G) ≤ S ∧ l.prod = g}','products of the subsequences'),
('S3',S,'(∀ T ∈ F, P T) ∧ F.sum ≤ S','(∀ T ∈ F, P T) ∧ ∀ T ∈ F, T ≤ S','subsequences not disjoint'),
('S4',S,'F.card = k ∧ (∀ T ∈ F, P T) ∧ F.sum ≤ S','F.card = k ∧ (∀ T ∈ F, P T) ∧ F.sum ≤ S ∧ F.Nodup','members pairwise different as sequences'),
('S5',S,'(∀ T ∈ F, P T) ∧ F.sum ≤ S','(∀ T ∈ F, P T) ∧ F.sum = S','members exhaust S'),
('S6',S,'  B ≠ 0 ∧ ∃ a ∈ prodSet B, a ∈ A','  ∃ a ∈ prodSet B, a ∈ A','empty block'),
('S7',S,'  B ≠ 0 ∧ ∃ a ∈ prodSet B, a ∈ A','  B ≠ 0 ∧ ∀ a ∈ prodSet B, a ∈ A','all the products in A'),
('S8',S,'IsBlock A B ∧ ∀ T < B, ¬ IsBlock A T','IsBlock A B ∧ ∀ T < B, T.card + 1 < B.card → ¬ IsBlock A T','minimality tested on too few subsequences'),
('P1',P,'(l.dropLast.inits.map List.prod).toFinset','(l.inits.map List.prod).toFinset','total product included'),
('P2',P,'(l.dropLast.inits.map List.prod).toFinset','(l.dropLast.inits.tail.map List.prod).toFinset','empty product excluded'),
('P3',P,'MulAut.conjNormal p.prod⁻¹','MulAut.conjNormal p.prod','conjugation on the other side'),
('P4',P,'p <+: V.dropLast ∧','p <+: V ∧','Omega with the total product'),
('I1',I,'  sSup {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne k S}','  sSup {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne k S} + 1','constant increased by one'),
('I2',I,'sInv (Set.Icc 1 ℓ) G','sInv (Set.Ico 1 ℓ) G','lengths < l'),
('I3',I,'S.card = smallDavenport 1 G + 1 →','S.card = smallDavenport 1 G →','f with length d(G)'),
('I4',I,'IsProductOne T ∧ T.card ≤ t}','IsProductOne T ∧ T.card < t}','f with strict inequality'),
('I5',I,'∃ t : List G, t.Sublist l ∧','∃ t : List G, t.Subperm l ∧','D_ord without the order'),
('I6',I,'∃ t : List G, t.Sublist l ∧','∃ t : List G, t <:+: l ∧','D_ord with consecutive terms'),
('M1',M,'(FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *','FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *','presentation with xyx^-1 = y^lam'),
('M2',M,'conj_y : x⁻¹ * y * x = y ^ lam','conj_y : x * y * x⁻¹ = y ^ lam','xyx^-1 = y^lam'),
('M3',M,'{FreeGroup.of 0 ^ m, FreeGroup.of 1 ^ n,','{FreeGroup.of 0 ^ n, FreeGroup.of 1 ^ m,','orders exchanged'),
('M4',M,'Subgroup.zpowers y ⊓ Subgroup.zpowers x = ⊥','Subgroup.zpowers y ⊓ Subgroup.zpowers x ≤ ⊤','trivial intersection dropped'),
('M5',M,'Subgroup.zpowers y ⊔ Subgroup.zpowers x = ⊤','Subgroup.zpowers y ⊔ Subgroup.zpowers x ≤ ⊤','generation dropped'),
('F1',F,'∀ g : Q, Commute g h → g ∈ cls.ker','∀ g : Q, Commute g h → g = g','centralizer condition dropped'),
('F2',F,'cls_surjective : Function.Surjective cls','cls_surjective : Function.Surjective cls ∨ True','surjectivity dropped'),
('F3',F,'card_ker : Nat.card cls.ker = q','card_ker : Nat.card cls.ker ∣ q','order of N only divides q'),
('F4',F,'S.card = A * q + b * M - 1 →\n    HasDisjoint IsProductOne','S.card = A * q + b * M →\n    HasDisjoint IsProductOne','LA: length increased by one'),
('F5',F,'S.card = A * q + b * M - 1 →\n    HasDisjoint (fun T','S.card = A * M + b * q - 1 →\n    HasDisjoint (fun T','LA_s: M and q exchanged in the length'),
('F6',F,'HasDisjoint IsProductOne (A + b - 1) S','HasDisjoint IsProductOne (A + b) S','LA: one more subsequence'),
('F7',F,'HasDisjoint IsProductOne (A + b - 1) S ∨ HasDisjoint (IsBlock F.N) (A * q + b - 1) S','HasDisjoint IsProductOne (A + b - 1) S ∨ HasDisjoint (IsBlock F.N) (A * q + b) S','LA: one more block'),
('F8',F,'HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S','HasDisjoint (fun T => IsProductOne T) (A + b - 1) S','LA_s: no bound on the length'),
('F10',F,'HasDisjoint (IsBlock F.N) (A * q + b - 1) S\n\nend FrobeniusData','HasDisjoint (IsBlock F.N) (A * q + b) S\n\nend FrobeniusData','LA_s: one more block'),
('F11',F,'T.card ≤ q) (A + b - 1) S','T.card ≤ q) (A + b) S','LA_s: one more subsequence'),
('F12',F,'S.card = A * q + b * M - 1 →\n    HasDisjoint IsProductOne','S.card = A * q + b * M - 2 →\n    HasDisjoint IsProductOne','LA: length decreased by one'),
('F9',F,'¬ ∃ T ≤ S, IsProductOne T ∧ T.card ≤ u','¬ ∃ T ≤ S, IsProductOne T ∧ T.card < u','short-free with strict inequality'),
('C1',C,'(partialSums Z - partialSums w).card','(partialSums Z + partialSums w).card','sums instead of differences'),
('C2',C,'(partialSums Z - partialSums w).card','(partialSums Z \\ partialSums w).card','set-theoretic difference'),
('C3',C,'head_ne_nil : Z ≠ []','head_ne_nil : Z ≠ [] ∨ True','empty Z allowed'),
('C4',C,'le : (Z : Multiset A) + (W.map fun w => (w : Multiset A)).sum ≤ V','le : (Z : Multiset A) ≤ V ∧ ∀ w ∈ W, (w : Multiset A) ≤ V','members not disjoint'),
('C5',C,'Z.length + (W.map List.length).sum','(W.map List.length).sum','length of Z omitted'),
('C6',C,'sum_eq_zero : ∀ w ∈ W, w.sum = 0','sum_eq_zero : ∀ w ∈ W, w.sum = w.sum','W_j not zero-sum'),
('C7',C,'head_sum : Z.sum = 0','head_sum : Z.sum = Z.sum','Z not zero-sum'),
]
env=dict(os.environ)
lp=subprocess.run(['lake','env','printenv','LEAN_PATH'],cwd=W,capture_output=True,text=True).stdout.strip().split(':')
lp=[p for p in lp if not p.startswith(W+'/')]
OUT=B+'/out'; SRC=B+'/src'
env['LEAN_PATH']=':'.join([OUT]+lp)
lean=subprocess.run(['lake','env','which','lean'],cwd=W,capture_output=True,text=True).stdout.strip()
OPT=['-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3']
def comp(rel,emit=True):
    src=f'{SRC}/{rel}'; o=f'{OUT}/{rel[:-5]}.olean'
    os.makedirs(os.path.dirname(o),exist_ok=True)
    cmd=[lean]+OPT+(['-o',o] if emit else [])+[src]
    r=subprocess.run(cmd,env=env,cwd=B,capture_output=True,text=True)
    return r.returncode,r.stdout+r.stderr
def reset():
    for f in FILES:
        os.makedirs(os.path.dirname(f'{SRC}/{f}'),exist_ok=True)
        shutil.copy(f'{BASE}/{f}',f'{SRC}/{f}')
test=open(f'{W}/Tests/SemanticChecks.lean',encoding='utf8').read().split('\n')
def decl(line):
    for i in range(line-1,-1,-1):
        m=re.match(r'(theorem|def|noncomputable def|example)\b\s*(\S*)',test[i])
        if m: return (m.group(2) if m.group(1)!='example' else f'example')+f'@{i+1}'
    return f'line {line}'
only=set(sys.argv[1:])
if os.path.exists(B): shutil.rmtree(B)
os.makedirs(B); reset()
os.makedirs(f'{SRC}/Tests'); shutil.copy(f'{W}/Tests/SemanticChecks.lean',f'{SRC}/Tests/SemanticChecks.lean')
for f in FILES:
    c,o=comp(f)
    if c: print('baseline',f,o); sys.exit(1)
t=time.time(); c,o=comp('Tests/SemanticChecks.lean',False)
print(f'baseline: exit {c}, {time.time()-t:.1f} s',o[:300],flush=True)
if c: sys.exit(1)
dirty=None
for (name,f,old,new,desc) in MUT:
    if only and name not in only: continue
    if dirty:
        reset()
        for g in [dirty]+DEPS[dirty]: comp(g)
    s=open(f'{SRC}/{f}',encoding='utf8').read()
    if s.count(old)==0: old=old.replace('fun w =>','fun w : List A =>')
    if s.count(old)!=1: print(f'{name}: pattern found {s.count(old)} times'); dirty=None; continue
    open(f'{SRC}/{f}','w',encoding='utf8').write(s.replace(old,new)); dirty=f
    bad=False
    for g in [f]+DEPS[f]:
        c,o=comp(g)
        if c: print(f'{name}: the mutated definitions do not compile: {g}: {o[:300]}',flush=True); bad=True; break
    if bad: continue
    t=time.time(); c,o=comp('Tests/SemanticChecks.lean',False)
    lines=[int(m.group(1)) for m in re.finditer(r'SemanticChecks\.lean:(\d+):\d+: error',o)]
    ds=[]
    for l in lines:
        d=decl(l)
        if d not in ds: ds.append(d)
    print(f'{name} [{desc}]: {"KILLED" if c else "SURVIVED"} ({time.time()-t:.0f} s), {len(ds)} declarations: '+', '.join(ds),flush=True)
print('end',flush=True)
