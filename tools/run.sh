#!/bin/bash
# push wip files, wait for the compile, print results
cd /home/claude/hfcheck; R=repos/FatManLean/open-math-agents
git add -A; git commit -qm "${1:-Work in progress on H2}" ; git push -q origin lean-check-hartree-fock 2>/tmp/push.log; H=$(git rev-parse HEAD)
RH=$(git ls-remote origin refs/heads/lean-check-hartree-fock | cut -f1)
if [ "$H" = "$RH" ]; then echo "PUSH OK $H"; else echo "PUSH FAILED local=$H remote=$RH"; cat /tmp/push.log; exit 1; fi
sleep 6
for i in $(seq 1 100); do s=$(gh api "$R/actions/runs?head_sha=$H&per_page=1" --jq '.workflow_runs[0]|"\(.id) \(.status) \(.conclusion)"' 2>/dev/null); case "$s" in *completed*) break;; esac; sleep 5; done
id=${s%% *}; job=$(gh api "$R/actions/runs/$id/jobs" --jq '.jobs[0].id'); gh api "$R/actions/jobs/$job/logs" 2>/dev/null | sed -E 's/^[0-9T:.Z-]+ //' | sed -n '/^== out/,/== END/p' > /home/claude/last.txt; echo "$s"
awk '/^== out\/3/{p=1} p' /home/claude/last.txt | grep -vE '^$|^/home/runner|linter|automatically included section|consider restructuring|^  omit |^  \[Decidable|^  T$|^  hv$' | cut -c1-${W:-700} | head -${N:-150}
