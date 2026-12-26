#!/bin/bash
# wait until a CI run newer than the given id exists
while true; do id=$(gh api "repos/FatManLean/open-math-agents/actions/runs?per_page=1" --jq '.workflow_runs[0].id' 2>/dev/null); [ "$id" != "51868131685" ] && [ -n "$id" ] && { echo "CI BACK $id $(date)" >> /home/claude/ci_back.txt; break; }; sleep 600; done
