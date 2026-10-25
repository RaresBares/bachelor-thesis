# latexmk configuration: pdfLaTeX, all build artifacts in build/.
$pdf_mode = 1;
$out_dir  = 'build';
$aux_dir  = 'build';
$pdflatex = 'pdflatex -interaction=nonstopmode -synctex=1 -file-line-error %O %S';

# Acronym list (glossaries package).
add_cus_dep('acn', 'acr', 0, 'makeglossaries');
add_cus_dep('glo', 'gls', 0, 'makeglossaries');
$clean_ext .= ' acr acn alg glo gls glg ist glsdefs';

# Draft proofs appendix: collect every proofs/*.tex (except the template and
# proofs already \input in a chapter or appendix) into build/proofs_index.tex.
# Each proof gets a section with "What is shown" and "Status" from its header.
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

    # A numeric prefix (e.g. 03_) only sets the order and is not printed.
    (my $title = $name) =~ s/^\d+[a-z]?_//;
    push @proofs, { name => $name, title => $title, doc => \%doc };
  }

  # Collect the index in a string and only write it when it changed, so that
  # editors watching build/ are not retriggered by every run.
  my $index = '';
  open(my $out, '>', \$index) or die "proofs_index: $!";

  # Proofs are grouped by the "Part" field of their header (in file order):
  # each part is a section, each proof a subsection of it.
  my ($count, $part) = (0, undef);
  for my $p (@proofs) {
    my %doc = %{$p->{doc}};
    # Each proof after the first starts on a new page.
    print $out "\\clearpage\n" if $count;
    if (!defined $part || ($doc{'Part'} // 'Other') ne $part) {
      $part = $doc{'Part'} // 'Other';
      print $out "\\section{" . $tex->($part) . "}\n";
    }
    print $out "\\subsection{" . $tex->($p->{title}) . "}\n\\label{app:proof_$p->{name}}\n";
    for my $k ('What is shown', 'Status') {
      print $out "\\noindent\\textit{$k:} " . $tex->($doc{$k}) . "\\par\n" if $doc{$k};
    }
    print $out "\\medskip\n\\input{proofs/$p->{name}}\n\n";
    $count++;
  }
  print $out "\\misspar{No draft proofs in proofs/}\n" unless $count;
  close $out;

  my $file = 'build/proofs_index.tex';
  my $old = '';
  if (open(my $in, '<', $file)) { local $/; $old = <$in>; close $in; }
  if ($old ne $index) {
    open(my $fh, '>', $file) or die "$file: $!";
    print $fh $index;
    close $fh;
  }
}

sub makeglossaries {
  my ($base_name, $path) = fileparse($_[0]);
  return system "makeglossaries", "-q", "-d", $path, $base_name;
}
