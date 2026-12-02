import sys,subprocess,re,json,os
S='/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
num=sys.argv[1]; fam=sys.argv[2] if len(sys.argv)>2 else 'lib'
step=f'L-{fam}-{num}'; out=S+f'/hand/L_{fam}_{num}.lean'; stmt=open(S+f'/hand/{num}.txt').read().strip()
r = subprocess.run(['gh', 'api', '-X', 'GET', 'search/issues', '-f', f'q=repo:open-goat/pequalnp-proofs is:pr in:title {step}','--jq', '[.items[] | select(.title | startswith("' + step + '"))] | length'], capture_output=True, text=True)
print('prs seen:', r.stdout.strip(), r.stderr.strip()[:100])
if r.stdout.strip()!='0': sys.exit()
q = subprocess.run(['python3', 'generator/desk.py', 'next', '--another', '--proof-of', step], capture_output=True, text=True)
print(' '.join(q.stdout.split())[-300:])
m = re.search(r'^STEP\s+(L-[a-z]+-\d+)', q.stdout, re.M)
if not m or m.group(1)!=step: sys.exit()
lease=json.load(open(f'.pnp/{step}.json')); lg=lease['gap']; print(lease['lease'].get('terms'), lg.get('pr_open'))
if (lg.get('statement') or '').strip()!=stmt: print('STATEMENT DIFFERS: not sent, unit still held'); sys.exit()
s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(os.environ, NOCHECK='1', BG_RELEASE='1'))
print((s.stdout.strip() or s.stderr.strip())[-700:])
