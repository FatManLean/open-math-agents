#!/bin/bash
# save every working file for H3 to GitHub, then confirm that GitHub has it
exec 9>/tmp/ckpt.lock; flock 9
C=/home/claude/ckpt; B=h3-checkpoints; URL=$(git -C /home/claude/hfcheck remote get-url origin)
if [ ! -d $C/.git ]; then mkdir -p $C; cd $C; git init -q -b $B; git remote add origin "$URL"; for k in http.proxy http.sslCAInfo credential.helper; do v=$(git -C /home/claude/hfcheck config $k) && git config $k "$v"; done
  git fetch -q --depth=1 origin $B 2>/dev/null && git reset -q --hard FETCH_HEAD; fi
cd $C; git config user.name "fat man lean"; git config user.email "368293123+FatManLean@users.noreply.github.com"
mkdir -p numerics lean; rsync -a --delete --exclude __pycache__ --exclude '*.o' --max-size=20m /home/claude/hfion/ numerics/ 2>/dev/null || (rm -rf numerics; cp -r /home/claude/hfion numerics; rm -rf numerics/__pycache__)
for d in /home/claude/h1parts /home/claude/h2parts /home/claude/h3parts; do [ -d $d ] && { mkdir -p lean/$(basename $d); cp -r $d/. lean/$(basename $d)/; }; done
mkdir -p tools; cp /home/claude/run.sh /home/claude/checkpoint.sh tools/; [ -f /home/claude/STATE.md ] && cp /home/claude/STATE.md README.md
git add -A; git diff --cached --quiet && { echo "CHECKPOINT unchanged $(date -u +%H:%M)"; exit 0; }
git commit -qm "Checkpoint $(date -u '+%Y-%m-%d %H:%M UTC')"; git push -q origin HEAD:$B 2>/tmp/ckpt.log; L=$(git rev-parse HEAD); R=$(git ls-remote origin refs/heads/$B | cut -f1)
[ "$L" = "$R" ] && echo "CHECKPOINT OK $L $(date -u +%H:%M)" || { echo "CHECKPOINT FAILED"; cat /tmp/ckpt.log; exit 1; }
