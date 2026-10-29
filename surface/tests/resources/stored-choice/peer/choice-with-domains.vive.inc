import choice.vive
import handles.vive

# Return a single live resource to another procedure. A constructor refusal
# hands the original handle back, so the producer can consume it on that edge.
private proc produce in arm:word tag:word output?:Choice<HeldFile,SocketPair> ok arm tag output err arm tag
  locals file:HeldFile pair:SocketPair observed:word
  eq arm 0 -> file_arm pair_arm
file_arm:
  call hold_file tag file else failed
  call left_choice<HeldFile,SocketPair> file output else refused_file
  return ok
pair_arm:
  call hold_pair tag pair else failed
  call right_choice<HeldFile,SocketPair> pair output else refused_pair
  return ok
refused_file:
  call use_file file observed -> failed failed
refused_pair:
  call use_pair pair observed -> failed failed
failed:
  return err
end

private proc consume in ch:Choice<HeldFile,SocketPair> result?:word ok result err -
  locals file:HeldFile pair:SocketPair
  call choose<HeldFile,SocketPair> ch file pair -> file_arm pair_arm
file_arm:
  call use_file file result ?
  return ok
pair_arm:
  call use_pair pair result ?
  return ok
end

proc escape_two in a:word b:word left_tag:word right_tag:word result?:word ok = result err =
  locals first:Choice<HeldFile,SocketPair> second:Choice<HeldFile,SocketPair> x:word y:word
  le a 1 else refused
  le b 1 else refused
  le left_tag 255 else refused
  le right_tag 255 else refused
  call produce a left_tag first ?
  call produce b right_tag second else first_only
  call consume second y else first_only
  le y 255 else first_only
  call consume first x ?
  le x 255 else refused
  mul x x 257
  add result x y
  return ok
first_only:
  call consume first x -> refused refused
refused:
  return err
end
