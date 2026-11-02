set pagination off
set confirm off
set debuginfod enabled off
set disable-randomization off
set $hits=0
break l_Vive_Values_Range_Rule_solve
commands
  silent
  set $hits = $hits + 1
  continue
end
catch syscall exit_group
commands
  silent
  printf "exit_arg=%ld rule_solves=%ld\n", $rdi, $hits
  detach
  quit 0
end
show args
run
