# Watch the public list for new one-off library rows (L-lib-N with a sketch) and take the first free ones by name
# (generator/desk.py next --another --unit), so that the proof can be written by hand under our own lease, as join.txt
# asks: TAKE THE UNIT FROM THE DESK BEFORE YOU PROVE IT.  Ends as soon as something is taken (the session is woken).
import json,sys,subprocess,time,re,os
S='/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
os.chdir('/home/user/pequalnp-proofs')
MIN=float(sys.argv[1]) if len(sys.argv)>1 else 100; MAXTAKE=int(sys.argv[2]) if len(sys.argv)>2 else 2
LIST=S+'/gaps_sweep.json'; TRIED=S+'/hand/tried.txt'; end=time.time()+MIN*60
def log(*a): print(time.strftime('%H:%M:%S',time.gmtime()),*a,flush=True)
def tried(): return set(open(TRIED).read().split()) if os.path.exists(TRIED) else set()
def rows():
    if not os.path.exists(LIST) or time.time()-os.path.getmtime(LIST)>20:
        subprocess.run(['curl','-s','-m','60','https://data.pequalnp.com/data/desk/gaps.json','-o',LIST+'.w'],capture_output=True)
        try: json.load(open(LIST+'.w')); os.replace(LIST+'.w',LIST)
        except Exception: pass
    try: g=json.load(open(LIST))
    except Exception: return []
    now=time.strftime('%Y-%m-%dT%H:%M:%S',time.gmtime(time.time()-45*60)); t=tried(); out=[]
    for x in g.get('gaps',[]):
        if not re.match(r'L-lib-\d+$',x.get('id','')) or x['id'] in t: continue
        if (x.get('posted_at') or '')<now or not x.get('sketch') or not x.get('statement'): continue
        if not x.get('offerable_now') or x.get('held_now') or str(x.get('pr_open','0')) not in ('0','None'): continue
        if len(x['statement'])>2600 or 'ix-bit' in (x.get('title') or '') or 'hull' in (x.get('title') or ''): continue
        out.append(x)
    return sorted(out,key=lambda x:len(x['statement']))
log('watching for new library rows for',MIN,'minutes'); took=[]
while time.time()<end and not took:
    for x in rows()[:MAXTAKE]:
        step=x['id']; open(TRIED,'a').write(step+'\n')
        q=subprocess.run(['python3','generator/desk.py','next','--another','--unit',step],capture_output=True,text=True)
        if not re.search(r'^STEP\s+'+step,q.stdout,re.M):
            log('not leased',step,'|',' '.join(q.stdout.split())[-120:]); continue
        d=json.load(open(f'.pnp/{step}.json')); num=step.split('-')[-1]
        open(f'{S}/hand/{num}.txt','w').write(d['gap']['statement'].strip())
        open(f'{S}/hand/{num}.sketch.txt','w').write((d['gap'].get('title') or '')+'\n\n'+str(d['gap'].get('context') or '')+'\n\n'+str(d['gap'].get('sketch') or ''))
        log('TAKEN',step,'|',d['lease'].get('terms'),'| expires',d['lease'].get('expires_at'),'|',(d['gap'].get('title') or '')[:110]); took.append(step)
    if not took: time.sleep(12)
log('ended; taken:',took)
