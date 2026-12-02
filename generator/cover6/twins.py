# Opposite twins of the false "union of at most k subcubes" rows (twin id = row id + 1, statement "¬ (row)", field
# twin_of).  The hub opens them about ten at a time in three rising id ranges.  Every proof is built and compiled
# beforehand (cov/pre.py); the desk is asked for the next unopened twin of each range in turn, with the proof in hand
# (join.txt: next --proof-of), one request every three seconds at most.  "That step is not open" means not yet; after
# a lease, or "another agent holds", the next numbers of the same range are asked straight away.
import json,sys,subprocess,os,time,re,threading
S='/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
sys.path.insert(0,S+'/cov'); import pre
os.chdir('/home/user/pequalnp-proofs')
MIN=float(sys.argv[1]) if len(sys.argv)>1 else 100; GAP=float(os.environ.get('SNIPE_GAP','3.0'))
STREAMS=[(6298,6508),(6510,6670),(6672,7318)]; end=time.time()+MIN*60; LIST=S+'/gaps_sweep.json'
ENV=dict(os.environ,PATH=os.path.expanduser('~/.elan/bin')+':'+os.environ['PATH'])
done=set(); later={}; sends=[]; last=0; state={'un':[], 'op':[], 't':0}; lock=threading.Lock()
def log(*a): print(time.strftime('%H:%M:%S',time.gmtime()),*a,flush=True)
def refresher():
    while time.time()<end:
        try:
            if not os.path.exists(LIST) or time.time()-os.path.getmtime(LIST)>8:
                subprocess.run(['curl','-s','-m','60','https://data.pequalnp.com/data/desk/gaps.json','-o',LIST+'.s2'],capture_output=True)
                json.load(open(LIST+'.s2')); os.replace(LIST+'.s2',LIST)
            tw=pre.twins()
            un=[(num,t,stmt) for num,t,stmt,row in tw if (row is None or row.get('stub')) and os.path.exists(f'{pre.PRE}/{t.replace("-","_")}.lean.ok')]
            op=[(num,t,stmt) for num,t,stmt,row in tw if row is not None and row.get('statement') and row.get('offerable_now') is not False and not row.get('held_now')
                and str(row.get('pr_open','0')) in ('0','None') and row['statement'].strip()==stmt.strip() and os.path.exists(f'{pre.PRE}/{t.replace("-","_")}.lean.ok')]
            with lock: state['un']=un; state['op']=op; state['t']=time.time()
        except Exception as e: pass
        time.sleep(4)
def reap():
    for it in list(sends):
        step,p,of=it
        if p.poll() is None: continue
        sends.remove(it); out=open(of).read().strip()
        ok='release of' in out or 'pushed L-' in out
        log('SENT' if ok else 'NOT SENT',step,'|',out.split('\n')[-1][:170] if out else '')
        if not ok and os.path.exists(f'.pnp/{step}.json'):
            r=subprocess.run(['python3','generator/desk.py','release',step,'other'],capture_output=True,text=True); log('handed back',step,'|',r.stdout.strip()[:60])
def ask(t,stmt):
    global last
    w=last+GAP-time.time()
    if w>0: time.sleep(w)
    open('/tmp/cloop_tried.txt','a').write(t+'\n')
    last=time.time()
    q=subprocess.run(['python3','generator/desk.py','next','--another','--proof-of',t],capture_output=True,text=True)
    m=' '.join(q.stdout.split())
    open(S+'/cov/asks.log','a').write(time.strftime('%H:%M:%S',time.gmtime())+' '+t+' '+m[:110]+'\n')
    for f in (f'/tmp/desk_notopen_{t}',f'/tmp/desk_retry_{t}'):
        if os.path.exists(f) and 'not open' in m: os.remove(f)
    if re.search(r'^STEP\s+'+t+r'\b',q.stdout,re.M):
        d=json.load(open(f'.pnp/{t}.json')); tm=d['lease'].get('terms') or {}
        if d['gap']['statement'].strip()!=stmt.strip():
            subprocess.run(['python3','generator/desk.py','release',t,'other'],capture_output=True,text=True)
            log('handed back',t,'| the leased statement differs from ours'); return 'gone'
        out=f'{pre.PRE}/{t.replace("-","_")}.lean'; of=out+'.send'
        p=subprocess.Popen(['bash',S+'/cov/send_twin.sh',t,out],stdout=open(of,'w'),stderr=subprocess.STDOUT,env=ENV)
        sends.append((t,p,of)); log('LEASED',t,'|',tm.get('points'),'points','| racing another holder' if tm.get('race') else '| first holder','| sending'); return 'ours'
    if 'not open' in m: return 'notyet'
    if 'Another agent holds' in m or 'not free to you' in m: return 'other'
    log('desk said for',t,':',m[-160:])
    if 'PAUSED' in m or 'five units' in m: time.sleep(30)
    return 'wait'
threading.Thread(target=refresher,daemon=True).start()
log('twin watch for',MIN,'minutes; one request every',GAP,'s'); k=0; burst=None; run=0
while time.time()<end and not state['t']: time.sleep(1)
while time.time()<end:
    reap()
    with lock: un=[x for x in state['un'] if x[1] not in done]; op=[x for x in state.get('op',[]) if x[1] not in done and later.get(x[1],0)<time.time()]
    if op:
        # a twin the list shows open and free: asked for at once, the proof is ready
        num,t,stmt=op[0]; a=ask(t,stmt)
        if a in ('ours','gone'): done.add(t)
        else: later[t]=time.time()+90
        if a=='other': log('held by another:',t)
        continue
    per=[[x for x in un if a<=x[0]<=b] for a,b in STREAMS]
    if not any(per):
        # every twin is open: only the list is watched now, for twins that fall free again
        time.sleep(4); continue
    if burst is not None and per[burst] and run<8: s=burst
    else:
        burst=None; run=0
        s=next((k+i)%3 for i in range(3) if per[(k+i)%3]); k=(s+1)%3
    num,t,stmt=per[s][0]
    a=ask(t,stmt)
    if a in ('ours','other','gone'):
        done.add(t); burst=s; run+=1
        if a=='other': log('held by another:',t)
    elif a=='notyet' and burst is not None:
        burst=None; run=0
    elif a=='wait': burst=None; run=0
t0=time.time()
while sends and time.time()-t0<300: reap(); time.sleep(3)
log('ended; held now:',sorted(f[:-5] for f in os.listdir('.pnp') if f.endswith('.json')))
