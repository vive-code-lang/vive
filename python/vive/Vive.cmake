# Reconfigure when an import or the compiler changes. A package edit can change
# the set of translation units, so it must run before CMake builds its graph.
function(vive_generate source output)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  get_filename_component(output "${output}" ABSOLUTE BASE_DIR "${CMAKE_CURRENT_BINARY_DIR}")
  execute_process(
    COMMAND "${Python3_EXECUTABLE}" -I -m vive.stage "${source}" "${output}" ${ARGN} --print-inputs
    WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}"
    OUTPUT_VARIABLE inputs OUTPUT_STRIP_TRAILING_WHITESPACE
    COMMAND_ERROR_IS_FATAL ANY)
  string(REPLACE "\n" ";" inputs "${inputs}")
  set(files)
  foreach(path IN LISTS inputs)
    if(EXISTS "${path}")
      list(APPEND files "${path}")
    else()
      # Check for a new local override without watching sibling build outputs.
      file(GLOB overrides CONFIGURE_DEPENDS "${path}")
    endif()
  endforeach()
  set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS ${files})
  include("${output}/sources.cmake")
  foreach(var VIVE_SOURCES VIVE_RUNTIME_SOURCES VIVE_INCLUDE_DIRS)
    set(${var} "${${var}}" PARENT_SCOPE)
  endforeach()
endfunction()
