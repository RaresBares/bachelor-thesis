# latexmk configuration: pdfLaTeX, all build artifacts in build/.
$pdf_mode = 1;
$out_dir  = 'build';
$aux_dir  = 'build';
$pdflatex = 'pdflatex -interaction=nonstopmode -synctex=1 -file-line-error %O %S';

# Acronym list (glossaries package).
add_cus_dep('acn', 'acr', 0, 'makeglossaries');
add_cus_dep('glo', 'gls', 0, 'makeglossaries');
$clean_ext .= ' acr acn alg glo gls glg ist glsdefs';

# Result chapters: collect every proofs/*.tex (except the template and
# proofs already \input in a chapter or appendix) into build/proofs_index.tex.
# Each file gets a section with "What is shown" and "Status" from its header.
{
  my %esc = ('\\' => '\textbackslash{}', '&' => '\&', '%' => '\%', '$' => '\$',
             '#' => '\#', '_' => '\_', '{' => '\{', '}' => '\}',
             '~' => '\textasciitilde{}', '^' => '\textasciicircum{}');
  my $tex = sub { my $s = shift; $s =~ s/([\\&%\$#_{}~^])/$esc{$1}/g; $s };

  my %used;
  for my $f (glob('chapters/*.tex'), glob('appendix/*.tex')) {
    open(my $fh, '<', $f) or next;
    while (<$fh>) {
      s/(?<!\\)%.*//;
      $used{$1} = 1 while /\\input\{proofs\/([^}]+?)(?:\.tex)?\}/g;
    }
    close $fh;
  }

  mkdir 'build';
  my @proofs;
  for my $f (sort glob('proofs/*.tex')) {
    my ($name) = $f =~ m{proofs/(.+)\.tex$};
    next if $name eq 'template' || $used{$name};

    my (%doc, $key);
    open(my $fh, '<', $f) or next;
    while (<$fh>) {
      last unless /^%/;
      if (/^%  (\w[^:]*):\s*$/) { $key = $1; }
      elsif (defined $key && /^%    (.*\S)/) { $doc{$key} .= ($doc{$key} ? ' ' : '') . $1; }
      else { undef $key; }
    }
    close $fh;

    # The heading is the "Title" field; without it the file name is used. A
    # numeric prefix (e.g. 03_) only sets the order and is not printed.
    (my $title = $name) =~ s/^\d+[a-z]?_//;
    $title = $doc{'Title'} if $doc{'Title'};
    push @proofs, { name => $name, title => $title, doc => \%doc };
  }

  # Collect the index in a string and only write it when it changed, so that
  # editors watching build/ are not retriggered by every run.
  my $index = '';
  open(my $out, '>', \$index) or die "proofs_index: $!";

  # Files are grouped by the "Part" field of their header (in file order):
  # each part is a chapter (label ch:<slug>), each file a section of it. A
  # chapter ends with proofs/overview/<slug>.tex, if present, where the slug is
  # the part in lower case with "_" for spaces (e.g. far_fields.tex).
  my $slug = sub { (my $s = lc shift) =~ s/\W+/_/g; $s };
  my $overview = sub {
    my $f = "proofs/overview/" . $slug->(shift);
    print $out "\\clearpage\n\\input{$f}\n\n" if -e "$f.tex";
  };
  my ($count, $part) = (0, undef);
  for my $p (@proofs) {
    my %doc = %{$p->{doc}};
    my $new_part = $doc{'Part'} // 'Other';
    $overview->($part) if defined $part && $new_part ne $part;
    # Each proof after the first starts on a new page.
    print $out "\\clearpage\n" if $count;
    if (!defined $part || $new_part ne $part) {
      $part = $new_part;
      print $out "\\chapter{" . $tex->($part) . "}\n\\label{ch:" . $slug->($part) . "}\n";
      # A chapter starts with proofs/notation/<slug>.tex, if present.
      my $notation = "proofs/notation/" . $slug->($part);
      print $out "\\input{$notation}\n\\clearpage\n" if -e "$notation.tex";
    }
    print $out "\\section{" . $tex->($p->{title}) . "}\n\\label{app:proof_$p->{name}}\n";
    my @info = grep { $doc{$_} } ('What is shown', 'Status');
    # Sections marked "Final: yes" are finished text and get no info box.
    if (@info && !$doc{'Final'}) {
      print $out "\\begin{resultinfo}\n";
      print $out join("\\\\[2pt]\n", map { "\\textit{$_:} " . $tex->($doc{$_}) } @info) . "\n";
      print $out "\\end{resultinfo}\n";
    }
    print $out "\\input{proofs/$p->{name}}\n\n";
    $count++;
  }
  $overview->($part) if defined $part;
  print $out "\\misspar{No draft proofs in proofs/}\n" unless $count;
  close $out;

  # The full index, and one index per part (build/proofs_index_<slug>.tex),
  # which thesis.tex uses to compile a single result chapter.
  my %files = ('build/proofs_index.tex' => $index);
  for my $chunk (split /(?=\\chapter\{)/, $index) {
    next unless $chunk =~ /^\\chapter\{([^}]*)\}/;
    $files{'build/proofs_index_' . $slug->($1) . '.tex'} = $chunk;
  }
  for my $file (sort keys %files) {
    my $old = '';
    if (open(my $in, '<', $file)) { local $/; $old = <$in>; close $in; }
    if ($old ne $files{$file}) {
      open(my $fh, '>', $file) or die "$file: $!";
      print $fh $files{$file};
      close $fh;
    }
  }
}

sub makeglossaries {
  my ($base_name, $path) = fileparse($_[0]);
  return system "makeglossaries", "-q", "-d", $path, $base_name;
}
