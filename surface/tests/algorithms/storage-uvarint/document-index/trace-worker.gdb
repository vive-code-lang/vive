# Linux x86-64 System V ABI: id and alias are arguments 3 and 4 at entry.
set language c
set pagination off
set confirm off
set disable-randomization off
set breakpoint pending off
set $vive_hits = 0
break *vive_doc_index_key
commands
  silent
  set $vive_hits = $vive_hits + 1
  printf "VIVE_KEY_ENTRY %llu %llu\n", (unsigned long long)$rdx, (unsigned long long)$rcx
  continue
end
run
if $_isvoid($_exitcode)
  echo VIVE_KEY_INCOMPLETE\n
  quit 1
end
printf "VIVE_KEY_FINISH %llu %d\n", (unsigned long long)$vive_hits, $_exitcode
quit $_exitcode
