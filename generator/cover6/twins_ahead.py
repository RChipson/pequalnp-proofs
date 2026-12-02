# Build and compile, ahead of release, the proof of the opposite twin of a false "union of at most k subcubes" row.
# twin id = row id + 1, twin statement = "¬ (" + row statement + ")"  (seen on every released twin: field twin_of).
import json,sys,subprocess,os,time
sys.path.insert(0,'/home/user/pequalnp-proofs/generator/cover6'); import gencov
S='/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
os.chdir('/home/user/pequalnp-proofs'); PRE=S+'/cov/pre'
def twins():
    g=json.load(open(S+'/gaps_sweep.json')); by={x['id']:x for x in g['gaps']}; out=[]
    for x in g['gaps']:
        if 'axis-aligned subcubes' not in (x.get('title') or ''): continue
        st=(x.get('statement') or '').strip()
        if not st or st.startswith('¬'): continue
        p=int(x['id'].split('-')[-1]); t=f'L-lib-{p+1}'
        out.append((p+1,t,'¬ ('+st+')',by.get(t)))
    return sorted(out)
def make(t,stmt,lock=0):
    out=f'{PRE}/{t.replace("-","_")}.lean'
    if os.path.exists(out+'.ok'): return 'ok'
    if os.path.exists(out+'.no'): return 'no'
    text,facts=gencov.build(t,stmt)
    if text is None: open(out+'.no','w').write(str(facts)); return 'no'
    open(out,'w').write(text); open(out+'.stmt','w').write(stmt)
    c=subprocess.run(f'flock /tmp/lean_six_{lock}.lock python3 generator/onenot8k/compile_capped.py {out} 8 200',shell=True,capture_output=True,text=True)
    if c.returncode==0: open(out+'.ok','w').write(c.stdout.strip().split('\n')[-1]); return 'ok'
    open(out+'.no','w').write('does not compile: '+c.stdout.strip()[-100:]); return 'no'
if __name__=='__main__':
    lock=int(sys.argv[1]); N=int(sys.argv[2]) if len(sys.argv)>2 else 9999
    STREAMS=[(6298,6508),(6510,6670),(6672,7318)]
    todo=[x for x in twins() if x[3] is None or x[3].get('stub')]
    order=[]; per=[[x for x in todo if a<=x[0]<=b] for a,b in STREAMS]
    for i in range(max(len(s) for s in per)):
        for s in per:
            if i<len(s): order.append(s[i])
    n=0
    for k,(num,t,stmt,_) in enumerate(order):
        if k%2!=lock: continue
        r=make(t,stmt,lock); n+=1
        print(time.strftime('%H:%M:%S',time.gmtime()),t,r,flush=True)
        if n>=N: break
